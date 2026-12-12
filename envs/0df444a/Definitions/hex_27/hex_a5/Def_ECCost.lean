-- Prove2me | Definitions.hex_27.hex_a5.Def_ECCost
-- name    : ECCost
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:16:00.353318+00:00
-- url     : https://prove2.me/theorems/27a5813a-9c2f-58d7-834d-308165a60126
-- title:
--   Channel projections and bounds on preparation cost
-- statement:
--   An isometry sends a maximally mixed input to a normalized projection. Its formation cost is bounded below, at each block length, by an output entropy minus the corresponding Holevo quantity per use. For the product of two such projections an orthonormal basis of the joint input gives a pure ensemble. A uniform bound on the ranks of the output marginals controls the one-shot cost.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, pp. 5–6, Lemma 4 and proof of Theorem 1.

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import Definitions.hex_11.hex_ff.Def_ECStates

-- EntanglementCost.Roof
/-! Existence of decompositions and order properties of the two infima. -/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy Channels
open scoped Matrix ComplexOrder

variable {A B I J : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def eigenstate (ρ : DensityMatrix I) (k : I) : DensityMatrix I :=
  pureState (fun j => (ρ.positive.isHermitian.eigenvectorUnitary : Matrix I I ℂ) j k)
    (EntropyMixtures.unitaryWeights_col_sum ρ.positive.isHermitian.eigenvectorUnitary k)

theorem spectral_mixture (ρ : DensityMatrix I) :
    DensityMatrix.mixture ρ.weights ρ.weights_nonneg ρ.weights_sum (eigenstate ρ) = ρ := by
  apply DensityMatrix.ext
  ext i j
  rw [DensityMatrix.mixture_matrix, Matrix.sum_apply,
    EntropyMixtures.densityMatrix_spectral_entry ρ i j]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.smul_apply, eigenstate, pureState, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul]
  ring

def spectral (ρ : DensityMatrix (A × B)) : Decomposition ρ where
  Label := A × B
  p := ρ.weights
  nonneg := ρ.weights_nonneg
  total := ρ.weights_sum
  state := eigenstate ρ
  pure := fun _ => ⟨_, rfl⟩
  average := spectral_mixture ρ

theorem Decomposition.mean_nonneg {ρ : DensityMatrix (A × B)} (e : Decomposition ρ) :
    0 ≤ e.mean :=
  Finset.sum_nonneg fun j _ => mul_nonneg (e.nonneg j) (alice (e.state j)).vonNeumann_nonneg

theorem le_formationNats {ρ : DensityMatrix (A × B)} {s : ℝ}
    (h : ∀ e : Decomposition ρ, s ≤ e.mean) : s ≤ formationNats ρ := by
  unfold formationNats
  refine le_csInf ⟨_, spectral ρ, rfl⟩ ?_
  rintro _ ⟨e, rfl⟩
  exact h e

theorem formationNats_le {ρ : DensityMatrix (A × B)} (e : Decomposition ρ) :
    formationNats ρ ≤ e.mean := by
  unfold formationNats
  refine csInf_le ?_ ⟨e, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact f.mean_nonneg

theorem formation_nonneg (ρ : DensityMatrix (A × B)) : 0 ≤ formation ρ :=
  div_nonneg (le_formationNats fun e => e.mean_nonneg) Scalar.log_two_pos.le

theorem cost_le_block (ρ : DensityMatrix (A × B)) (n : ℕ) :
    cost ρ ≤ formation (copies ρ n) / ((n + 1 : ℕ) : ℝ) := by
  unfold cost
  refine csInf_le ?_ ⟨n, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact div_nonneg (formation_nonneg _) (Nat.cast_nonneg _)

theorem cost_le_formation (ρ : DensityMatrix (A × B)) : cost ρ ≤ formation ρ := by
  simpa only [copies, zero_add, Nat.cast_one, div_one] using! cost_le_block ρ 0

theorem le_cost {ρ : DensityMatrix (A × B)} {s : ℝ}
    (h : ∀ n : ℕ, s ≤ formation (copies ρ n) / ((n + 1 : ℕ) : ℝ)) : s ≤ cost ρ := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n, rfl⟩
  exact h n

theorem cost_nonneg (ρ : DensityMatrix (A × B)) : 0 ≤ cost ρ :=
  le_cost fun _ => div_nonneg (formation_nonneg _) (Nat.cast_nonneg _)

theorem IsPure.map {ρ : DensityMatrix I} (h : IsPure ρ) (V : Matrix J I ℂ)
    {σ : DensityMatrix J} (hσ : σ.matrix = V * ρ.matrix * Vᴴ) : IsPure σ := by
  obtain ⟨v, hv⟩ := h
  refine ⟨V *ᵥ v, ?_⟩
  rw [hσ, hv, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem mixture_output {L : Type} [Fintype L] {K : Type} [Fintype K]
    (T : KrausChannel I J K) (p : L → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ρ : L → DensityMatrix I) :
    DensityMatrix.mixture p hp hs (fun i => T.output (ρ i)) =
      T.output (DensityMatrix.mixture p hp hs ρ) := by
  apply DensityMatrix.ext
  change (∑ i, (p i : ℂ) • T.linearMap (ρ i).matrix) =
    T.linearMap (∑ i, (p i : ℂ) • (ρ i).matrix)
  simp only [map_sum, map_smul]

end EntanglementCost

end

-- EntanglementCost.Projection
/-! Channel ranges, regrouping of tensor products, and output entropy. -/

noncomputable section
namespace EntanglementCost

open Nonadditivity Entropy Channels RegularizedHolevo
open scoped Matrix Kronecker ComplexOrder

variable {A B C D I J : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem marginal_embedding (T : KrausChannel I A B) (ρ : DensityMatrix I) :
    alice (T.stinespringChannel.output ρ) = T.output ρ := by
  apply DensityMatrix.ext
  ext i j
  simpa only [alice, Matrix.sum_apply, Matrix.submatrix_apply, KrausChannel.output_matrix]
    using T.stinespring_partialTrace_environment ρ.matrix i j

theorem alice_mixture {L : Type} [Fintype L] (p : L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (ρ : L → DensityMatrix (A × B)) :
    alice (DensityMatrix.mixture p hp hs ρ) =
      DensityMatrix.mixture p hp hs (fun i => alice (ρ i)) := by
  apply DensityMatrix.ext
  ext i j
  simp only [alice, DensityMatrix.mixture_matrix, Matrix.sum_apply, Matrix.submatrix_apply,
    Matrix.smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem alice_joint (ρ : DensityMatrix (A × B)) (σ : DensityMatrix (C × D)) :
    alice (joint ρ σ) = (alice ρ).tensor (alice σ) := by
  apply DensityMatrix.ext
  ext ⟨a,c⟩ ⟨a',c'⟩
  simp only [alice, Matrix.sum_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
    DensityMatrix.tensor_matrix, Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

variable [Nonempty I] [Nonempty J]

theorem projection_matrix (T : KrausChannel I A B) :
    (projection T).matrix =
      ((1 / (Fintype.card I : ℝ) : ℝ) : ℂ) • (T.stinespring * T.stinespringᴴ) := by
  rw [projection, KrausChannel.output_matrix, KrausChannel.stinespringChannel_map]
  simp only [maximallyMixed, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

theorem projection_tensor (T : KrausChannel I A B) (S : KrausChannel J C D) :
    projection (T.tensor S) = joint (projection T) (projection S) := by
  apply DensityMatrix.ext
  ext ⟨a,c⟩ ⟨b,d⟩
  change (projection (T.tensor S)).matrix (a,c) (b,d) =
    (projection T).matrix (a.1,c.1) (b.1,d.1) * (projection S).matrix (a.2,c.2) (b.2,d.2)
  simp only [projection_matrix, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    KrausChannel.stinespring, KrausChannel.tensor, Matrix.kroneckerMap_apply, star_mul,
    Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, one_div, mul_inv,
    Complex.ofReal_mul, smul_eq_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem projection_power (T : KrausChannel I A B) (n : ℕ) :
    copies (projection T) n = projection (positiveTensorPower T n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change joint (copies (projection T) n) (projection T) =
      projection ((positiveTensorPower T n).tensor T)
    rw [ih, projection_tensor]

omit [DecidableEq B] in
theorem projection_entropy_power (T : KrausChannel I A B) (n : ℕ) :
    ((positiveTensorPower T n).output (maximallyMixed _)).vonNeumann =
      ((n + 1 : ℕ) : ℝ) * (T.output (maximallyMixed I)).vonNeumann := by
  induction n with
  | zero =>
    change (T.output (maximallyMixed I)).vonNeumann = ((0 + 1 : ℕ) : ℝ) * _
    simp only [zero_add, Nat.cast_one, one_mul]
  | succ n ih =>
    have he (U : KrausChannel (PositiveTensorIndex I n) (PositiveTensorIndex A n)
        (PositiveTensorIndex B n)) :
        ((U.tensor T).output (maximallyMixed _)).vonNeumann =
        (U.output (maximallyMixed _)).vonNeumann + (T.output (maximallyMixed _)).vonNeumann := by
      have hm : (maximallyMixed (PositiveTensorIndex I n)).tensor (maximallyMixed I) =
          maximallyMixed (PositiveTensorIndex I n × I) := by
        apply DensityMatrix.ext
        simp [DensityMatrix.tensor, maximallyMixed, Matrix.smul_kronecker, Matrix.kronecker_smul,
          smul_smul, Fintype.card_prod, div_eq_inv_mul, mul_comm]
      rw [← hm, KrausChannel.tensor_output_entropy]
    apply (he (positiveTensorPower T n)).trans
    rw [ih, Nat.cast_add (n + 1) 1, Nat.cast_one, add_mul, one_mul]

end EntanglementCost

end

-- EntanglementCost.Lower
/-!
# The separate lower bounds in Lemma 4

The complement of the Stinespring range has zero weight in the average.
Positivity gives zero weight there for every positive-probability component.
-/

noncomputable section
namespace EntanglementCost

open Nonadditivity Entropy Channels StateEnsembles RegularizedHolevo ActualConsequences
open scoped Matrix ComplexOrder

variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [DecidableEq I] [Nonempty I]

theorem IsPure.idempotent {ρ : DensityMatrix A} (h : IsPure ρ) :
    ρ.matrix * ρ.matrix = ρ.matrix := by
  obtain ⟨v, hv⟩ := h
  have htr := ρ.normalized
  rw [hv] at htr
  have dot : star v ⬝ᵥ v = 1 := by
    rw [dotProduct_comm]
    exact htr
  rw [hv, Matrix.vecMulVec_mul_vecMulVec, dot, one_smul]

private theorem annihilates {ρ : DensityMatrix (A × B)} (e : Decomposition ρ)
    (R : Matrix (A × B) (A × B) ℂ) (hR : R * ρ.matrix = 0)
    (j : e.Label) (hj : e.p j ≠ 0) : R * (e.state j).matrix = 0 := by
  let q (i : e.Label) := ((e.p i : ℂ) • (R * (e.state i).matrix * Rᴴ)).trace
  have hpos (i : e.Label) : 0 ≤ q i :=
    (((e.state i).positive.mul_mul_conjTranspose_same R).smul
      (show (0 : ℂ) ≤ (e.p i : ℂ) by exact_mod_cast e.nonneg i)).trace_nonneg
  have hsum : ∑ i, q i = 0 := by
    have h := congrArg (fun X : Matrix (A × B) (A × B) ℂ => (R * X * Rᴴ).trace)
      (congrArg DensityMatrix.matrix e.average)
    simpa only [q, DensityMatrix.mixture_matrix, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_sum, hR, Matrix.zero_mul, Matrix.trace_zero] using h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hpos i)).mp hsum j (Finset.mem_univ _)
  simp only [q, Matrix.trace_smul, smul_eq_mul, mul_eq_zero, Complex.ofReal_eq_zero,
    hj, false_or] at hz
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [Matrix.conjTranspose_mul, (e.state j).positive.isHermitian.eq,
    ← Matrix.mul_assoc, Matrix.mul_assoc R, (e.pure j).idempotent]
  exact hz

theorem component_in_range (T : KrausChannel I A B)
    (e : Decomposition (projection T)) (j : e.Label) (hj : e.p j ≠ 0) :
    ∃ ρ : DensityMatrix I, T.stinespringChannel.output ρ = e.state j := by
  let V := T.stinespring
  let X := (e.state j).matrix
  let R := 1 - V * Vᴴ
  have hV : R * V = 0 := by
    rw [show R = 1 - V * Vᴴ from rfl, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      show Vᴴ * V = 1 from T.stinespring_isometry, Matrix.mul_one, sub_self]
  have hR : R * (projection T).matrix = 0 := by
    rw [projection_matrix, Matrix.mul_smul, ← Matrix.mul_assoc, hV, Matrix.zero_mul, smul_zero]
  have hleft : V * Vᴴ * X = X := by
    have h : R * X = 0 := annihilates e R hR j hj
    rw [show R = 1 - V * Vᴴ from rfl, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h.symm
  have hright : X * (V * Vᴴ) = X := by
    have hX : Xᴴ = X := (e.state j).positive.isHermitian.eq
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX] using
      congrArg Matrix.conjTranspose hleft
  have htr : (Vᴴ * X * V).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hleft]
    exact (e.state j).normalized
  refine ⟨⟨Vᴴ * X * V, (e.state j).positive.conjTranspose_mul_mul_same V, htr⟩, ?_⟩
  apply DensityMatrix.ext
  rw [KrausChannel.output_matrix, KrausChannel.stinespringChannel_map]
  change V * (Vᴴ * X * V) * Vᴴ = X
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hleft, Matrix.mul_assoc, hright]

theorem formation_lower [Nonempty A] (T : KrausChannel I A B) :
    (T.output (maximallyMixed I)).vonNeumann / Real.log 2 - T.holevoBits ≤
      formation (projection T) := by
  rw [formation, KrausChannel.holevoBits, ← sub_div]
  apply div_le_div_of_nonneg_right _ Scalar.log_two_pos.le
  apply le_formationNats
  intro e
  let σ (i : e.Label) := if e.p i = 0 then T.output (maximallyMixed I) else alice (e.state i)
  have hmem (i : e.Label) : σ i ∈ T.outputs := by
    dsimp only [σ]
    split
    · exact ⟨_, rfl⟩
    · rename_i hi
      obtain ⟨ρ, hρ⟩ := component_in_range T e i hi
      exact ⟨ρ, by rw [← hρ, marginal_embedding]⟩
  have havg : DensityMatrix.mixture e.p e.nonneg e.total σ = T.output (maximallyMixed I) := by
    rw [← marginal_embedding, show T.stinespringChannel.output (maximallyMixed I) = _ from e.average.symm, alice_mixture]
    apply DensityMatrix.ext
    rw [DensityMatrix.mixture_matrix, DensityMatrix.mixture_matrix]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : e.p i = 0 <;> simp [σ, hi]
  have hmean : (∑ i, e.p i * (σ i).vonNeumann) = e.mean := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : e.p i = 0 <;> simp [σ, hi]
  have hi : (Ensemble.ofFinite e.p e.nonneg e.total σ hmem).information ≤ T.holevo :=
    le_csSup (information_bddAbove T.outputs) ⟨Ensemble.ofFinite e.p e.nonneg e.total σ hmem, rfl⟩
  rw [Ensemble.ofFinite_information, havg, hmean] at hi
  linarith only [hi]

theorem cost_lower [Nonempty A] (T : KrausChannel I A B) :
    (T.output (maximallyMixed I)).vonNeumann / Real.log 2 -
      (FiniteQuantumChannel.ofKraus T).regularizedHolevo ≤ cost (projection T) := by
  apply le_cost
  intro n
  rw [projection_power]
  have low := formation_lower (positiveTensorPower T n)
  rw [projection_entropy_power] at low
  have pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have upper := (FiniteQuantumChannel.ofKraus T).normalizedPowerHolevo_le_regularized n
  change (positiveTensorPower T n).holevoBits / ((n + 1 : ℕ) : ℝ) ≤ _ at upper
  apply (le_div_iff₀ pos).mpr
  apply le_trans _ low
  rw [mul_div_assoc, sub_mul, mul_comm _ (((n + 1 : ℕ) : ℝ))]
  exact sub_le_sub_left ((div_le_iff₀ pos).mp upper) _

end EntanglementCost

end

-- EntanglementCost.Joint
/-! The two upper bounds of Lemma 4 and the cost hierarchy in (4). -/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy Channels
open scoped Matrix ComplexOrder

variable {A B C D I J : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem schmidtNumber_attained (ρ : DensityMatrix (A × B)) :
    ∃ e : Decomposition ρ, ∀ j, (alice (e.state j)).matrix.rank ≤ schmidtNumber ρ := by
  let S := {r : ℕ | ∃ e : Decomposition ρ, ∀ j, (alice (e.state j)).matrix.rank ≤ r}
  have hS : S.Nonempty := ⟨Fintype.card A, spectral ρ, fun _ => Matrix.rank_le_card_width _⟩
  exact Nat.sInf_mem hS

theorem rank_pos (ρ : DensityMatrix I) : 0 < ρ.matrix.rank := by
  rw [ρ.positive.isHermitian.rank_eq_card_non_zero_eigs]
  apply Fintype.card_pos_iff.mpr
  by_contra h
  have zero : ∀ i, ρ.weights i = 0 := fun i => by
    by_contra hi
    exact h ⟨i, hi⟩
  have hs := ρ.weights_sum
  simp only [zero, Finset.sum_const_zero, zero_ne_one] at hs

theorem entropy_le_log_rank (ρ : DensityMatrix I) :
    ρ.vonNeumann ≤ Real.log (ρ.matrix.rank : ℝ) := by
  let p := ρ.weights
  let s := Finset.univ.filter fun i => p i ≠ 0
  have hn (i : I) (hi : i ∈ s) : p i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := s) (w := p)
    (p := fun i => (p i)⁻¹)
    (fun i _ => ρ.weights_nonneg i) ((Finset.sum_filter_ne_zero _).trans ρ.weights_sum)
    (fun i hi => inv_pos.mpr (lt_of_le_of_ne (ρ.weights_nonneg i) (hn i hi).symm))
  have hrec : ∑ i ∈ s, p i * (p i)⁻¹ = (s.card : ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun i hi => mul_inv_cancel₀ (hn i hi))]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hlog : ∑ i ∈ s, p i * Real.log (p i) = ∑ i, p i * Real.log (p i) :=
    Finset.sum_filter_of_ne fun i _ h hi => h (by rw [hi, zero_mul])
  rw [ρ.positive.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  simp only [smul_eq_mul, Real.log_inv, mul_neg, Finset.sum_neg_distrib, hlog, hrec] at hj
  exact hj

theorem formation_le_of_rank {ρ : DensityMatrix (A × B)} (e : Decomposition ρ) {d : ℕ}
    (h : ∀ i, (alice (e.state i)).matrix.rank ≤ d) :
    formation ρ ≤ Scalar.log2 d := by
  apply div_le_div_of_nonneg_right _ Scalar.log_two_pos.le
  refine (formationNats_le e).trans ?_
  calc
    _ ≤ ∑ i, e.p i * Real.log (d : ℝ) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((entropy_le_log_rank _).trans (Real.log_le_log
        (Nat.cast_pos.mpr (rank_pos _)) (Nat.cast_le.mpr (h i)))) (e.nonneg i)
    _ = _ := by rw [← Finset.sum_mul, e.total, one_mul]

theorem formation_le_oneShot (ρ : DensityMatrix (A × B)) :
    formation ρ ≤ (oneShot ρ : ℝ) := by
  obtain ⟨e,he⟩ := schmidtNumber_attained ρ
  have h := formation_le_of_rank e (fun j => (he j).trans (Nat.le_pow_clog (by decide : 1 < 2) _))
  rwa [Scalar.log2, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_right₀ _
    Scalar.log_two_pos.ne'] at h

variable [Nonempty I] [Nonempty J]

theorem column_average (U : unitary (Matrix I I ℂ)) :
    DensityMatrix.mixture (fun _ : I => 1 / (Fintype.card I : ℝ)) (fun _ => by positivity)
      (by simp [Fintype.card_ne_zero]) (column U) = maximallyMixed I := by
  apply DensityMatrix.ext
  rw [DensityMatrix.mixture_matrix, ← Finset.smul_sum]
  suffices ∑ j, (column U j).matrix = 1 by rw [this]; rfl
  ext i j
  have h := congrArg (fun M : Matrix I I ℂ => M i j) (Unitary.coe_mul_star_self U)
  simpa only [column, pureState, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.mul_apply, Matrix.star_apply] using! h

theorem joint_upper (T : KrausChannel I A B) (S : KrausChannel J C D)
    (U : unitary (Matrix (I × J) (I × J) ℂ)) (d : ℕ)
    (hr : ∀ j, ((T.tensor S).output (column U j)).matrix.rank ≤ d) :
    formation (joint (projection T) (projection S)) ≤ Scalar.log2 d ∧
    oneShot (joint (projection T) (projection S)) ≤ Nat.clog 2 d := by
  rw [← projection_tensor]
  let R := T.tensor S
  let e : Decomposition (projection R) :=
    { Label := I × J
      p := fun _ => 1 / (Fintype.card (I × J) : ℝ)
      nonneg := fun _ => by positivity
      total := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div, mul_inv_cancel₀]
        exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      state := fun j => R.stinespringChannel.output (column U j)
      pure := fun j => IsPure.map (ρ := column U j) ⟨_, rfl⟩ R.stinespring
        (R.stinespringChannel_map _)
      average := by rw [mixture_output, column_average]; rfl }
  have he (j : e.Label) : (alice (e.state j)).matrix.rank ≤ d := by
    change (alice (R.stinespringChannel.output (column U j))).matrix.rank ≤ d
    rw [marginal_embedding]
    exact hr _
  refine ⟨formation_le_of_rank e he, Nat.clog_mono_right 2 ?_⟩
  unfold schmidtNumber
  exact Nat.sInf_le ⟨e, he⟩

end EntanglementCost

end

-- EntanglementCost.Discard
/-!
# Discarding one factor of a product

Take the local coordinate slices of every pure state in an ensemble.
These are submatrices of its coefficient matrix. Remove zero slices
before normalizing so no arbitrary replacement state is needed.
-/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy Channels
open scoped Matrix ComplexOrder

variable {A B C D L I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype I] [DecidableEq I] [Fintype L]

def coefficients (v : A × B → ℂ) : Matrix A B ℂ := fun a b => v (a,b)

theorem rank_coefficients {ρ : DensityMatrix (A × B)} {v : A × B → ℂ}
    (h : ρ.matrix = Matrix.vecMulVec v (star v)) :
    (alice ρ).matrix.rank = (coefficients v).rank := by
  have eq : (alice ρ).matrix = coefficients v * (coefficients v)ᴴ := by
    ext a b
    simp only [alice, h, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.vecMulVec_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply, coefficients]
  rw [eq, Matrix.rank_self_mul_conjTranspose]

private def mass (v : I → ℂ) := ∑ i, Complex.normSq (v i)

omit [DecidableEq I] in
private theorem mass_nonneg (v : I → ℂ) : 0 ≤ mass v :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (v i)

omit [DecidableEq I] in
private theorem mass_trace (v : I → ℂ) :
    (Matrix.vecMulVec v (star v)).trace = (mass v : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Complex.mul_conj, mass, Complex.ofReal_sum]

omit [DecidableEq I] in
private theorem norm_zero (v : I → ℂ) (h : ¬ 0 < mass v) : v = 0 := by
  have hz := le_antisymm (not_lt.mp h) (mass_nonneg v)
  funext i
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Complex.normSq_nonneg (v j))).mp hz i (Finset.mem_univ _))

private def normalized (v : I → ℂ) (h : 0 < mass v) : DensityMatrix I where
  matrix := (((mass v)⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec v (star v)
  positive := (Matrix.posSemidef_vecMulVec_self_star v).smul
    (show (0 : ℂ) ≤ (((mass v)⁻¹ : ℝ) : ℂ) by exact_mod_cast (inv_pos.mpr h).le)
  normalized := by
    rw [Matrix.trace_smul, mass_trace, smul_eq_mul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ h.ne', Complex.ofReal_one]

private theorem normalized_vector (v : I → ℂ) (h : 0 < mass v) :
    (normalized v h).matrix =
      Matrix.vecMulVec ((Real.sqrt (mass v)⁻¹ : ℂ) • v) (star ((Real.sqrt (mass v)⁻¹ : ℂ) • v)) := by
  let a := Real.sqrt (mass v)⁻¹
  have hh : (a : ℂ) * (a : ℂ) = ((mass v)⁻¹ : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_pos.mpr h).le]
  ext i j
  simp only [normalized, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [← hh]
  dsimp only [a]
  ring

theorem schmidtNumber_of_vectors (ρ : DensityMatrix (A × B)) (v : L → A × B → ℂ)
    (p : L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hm : ∑ i, (p i : ℂ) • Matrix.vecMulVec (v i) (star (v i)) = ρ.matrix)
    {r : ℕ} (hr : ∀ i, (coefficients (v i)).rank ≤ r) : schmidtNumber ρ ≤ r := by
  classical
  let S := {i : L // 0 < mass (v i)}
  let q (i : S) := p i.val * mass (v i.val)
  let σ (i : S) := normalized (v i.val) i.property
  have eq : ∑ i, (q i : ℂ) • (σ i).matrix = ρ.matrix := by
    let f (i : L) := (p i : ℂ) • Matrix.vecMulVec (v i) (star (v i))
    have h := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < mass (v i)) f
    have h0 : ∑ i : {i : L // ¬ 0 < mass (v i)}, f i.val = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [f, norm_zero _ i.property]
    rw [h0, add_zero] at h
    refine Eq.trans ?_ (h.trans hm)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [q, σ, normalized, smul_smul, mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ i.property.ne', mul_one, f]
  have hsum : ∑ i, q i = 1 := by
    have h := congrArg Matrix.trace eq
    simp only [Matrix.trace_sum, Matrix.trace_smul, DensityMatrix.normalized, smul_eq_mul,
      mul_one, ← Complex.ofReal_sum] at h
    exact_mod_cast h
  let e : Decomposition ρ :=
    { Label := S
      p := q
      nonneg := fun i => mul_nonneg (hp _) i.property.le
      total := hsum
      state := σ
      pure := fun i => ⟨_, normalized_vector _ i.property⟩
      average := DensityMatrix.ext eq }
  unfold schmidtNumber
  refine Nat.sInf_le (show r ∈ {d : ℕ | ∃ f : Decomposition ρ,
    ∀ j, (alice (f.state j)).matrix.rank ≤ d} from ⟨e, ?_⟩)
  intro i
  change (alice (normalized (v i.val) i.property)).matrix.rank ≤ r
  rw [rank_coefficients (normalized_vector _ _)]
  let a : ℂ := Real.sqrt (mass (v i.val))⁻¹
  change (a • coefficients (v i.val)).rank ≤ r
  have he : a • coefficients (v i.val) =
      (a • (1 : Matrix A A ℂ)) * coefficients (v i.val) := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  rw [he]
  exact (Matrix.rank_mul_le_right _ _).trans (hr _)

theorem schmidtNumber_le_joint (ρ : DensityMatrix (A × B)) (σ : DensityMatrix (C × D)) :
    schmidtNumber σ ≤ schmidtNumber (joint ρ σ) := by
  obtain ⟨e, he⟩ := schmidtNumber_attained (joint ρ σ)
  choose v hv using e.pure
  let slice (j : e.Label × (A × B)) (z : C × D) :=
    v j.1 ((j.2.1,z.1),(j.2.2,z.2))
  apply schmidtNumber_of_vectors σ slice (fun j => e.p j.1) (fun j => e.nonneg j.1)
  · ext i j
    have h (x : A × B) := congrArg
      (fun M : Matrix ((A × C) × (B × D)) ((A × C) × (B × D)) ℂ =>
        M ((x.1,i.1),(x.2,i.2)) ((x.1,j.1),(x.2,j.2)))
      (congrArg DensityMatrix.matrix e.average)
    simp only [DensityMatrix.mixture_matrix, Matrix.sum_apply, Matrix.smul_apply, hv,
      Matrix.vecMulVec_apply, Pi.star_apply] at h
    rw [Fintype.sum_prod_type]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, slice]
    rw [Finset.sum_comm]
    simp_rw [h]
    change ∑ x, ρ.matrix x x * σ.matrix i j = σ.matrix i j
    rw [← Finset.sum_mul, show ∑ x, ρ.matrix x x = 1 from ρ.normalized, one_mul]
  · rintro ⟨i,a,b⟩
    exact ((coefficients (v i)).rank_submatrix_le (a, ·) (b, ·)).trans
      ((rank_coefficients (hv i)).symm.le.trans (he i))

theorem oneShot_le_joint (ρ : DensityMatrix (A × B)) (σ : DensityMatrix (C × D)) :
    oneShot σ ≤ oneShot (joint ρ σ) :=
  Nat.clog_mono_right _ (schmidtNumber_le_joint ρ σ)

end EntanglementCost

end

-- EntanglementCost.Saving
/-!
# From the separate estimates to the saving in Theorem 1

This file handles the inequalities and the limit. Constructing the required
sequence of states from the two binary channels is a separate obligation.
-/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy Filter Topology

set_option exponentiation.threshold 350 in
theorem log_three_bound : 6 + Scalar.log2 3 < (7585 : ℝ) / 1000 := by
  have hn : (3 : ℕ)^200 < (2 : ℕ)^317 := by decide
  have hr : (3 : ℝ)^200 < (2 : ℝ)^317 := by exact_mod_cast hn
  have h := Real.log_lt_log (by positivity) hr
  rw [Real.log_pow, Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have hs : Scalar.log2 3 < (317 : ℝ) / 200 := by
    rw [Scalar.log2, div_lt_iff₀ Scalar.log_two_pos]
    linarith only [h]
  linarith only [hs]

theorem cost_le_log_dim {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : DensityMatrix (A × B)) :
    cost ρ ≤ Scalar.log2 (Fintype.card A) :=
  (cost_le_formation ρ).trans (formation_le_of_rank (spectral ρ) (fun _ =>
    Matrix.rank_le_card_width _))

theorem cost_le_qubits (ρ : PairState) (k : ℕ) (h : Fintype.card ρ.A ≤ 2^k) :
    cost ρ.state ≤ k := by
  have hpos : 0 < Fintype.card ρ.A :=
    (rank_pos (alice ρ.state)).trans_le (Matrix.rank_le_card_width _)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr h)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  exact (cost_le_log_dim ρ.state).trans ((div_le_iff₀ Scalar.log_two_pos).mpr hlog)

/-- At a given width, discarding one factor supplies the lower bound. -/
theorem excess_bound (ρ σ : PairState) (b : ℕ)
    (hs : 10 * (b : ℝ) + 24 - Scalar.log2 3 < cost σ.state)
    (hj : oneShot (joint ρ.state σ.state) ≤ 10 * b + 30) :
    0 ≤ (oneShot (joint ρ.state σ.state) : ℝ) - cost σ.state ∧
    (oneShot (joint ρ.state σ.state) : ℝ) - cost σ.state < 6 + Scalar.log2 3 := by
  have hle := (cost_le_formation σ.state).trans (formation_le_oneShot σ.state)
  have hu : (oneShot (joint ρ.state σ.state) : ℝ) ≤ 10 * (b : ℝ) + 30 := by
    exact_mod_cast hj
  exact ⟨sub_nonneg.mpr (hle.trans (Nat.cast_le.mpr (oneShot_le_joint ρ.state σ.state))),
    by linarith only [hs, hu]⟩

/-- A constant excess divided by a linearly growing cost tends to zero. -/
theorem fraction_limit (a s q : ℕ → ℝ)
    (h : ∀ k : ℕ, (2 * (k : ℝ) + 6) / 1656 ≤ a k ∧ a k ≤ s k ∧
      0 ≤ q k - s k ∧ q k - s k < 6 + Scalar.log2 3) :
    Tendsto (fun k => (a k + s k - q k) / min (a k) (s k)) atTop (𝓝 1) := by
  have high : Tendsto a atTop atTop := by
    have hpos : (0 : ℝ) < 1 / 1656 := by norm_num
    refine tendsto_atTop_mono (f := fun k : ℕ => (1 / 1656 : ℝ) * k) ?_
      ((tendsto_const_mul_atTop_of_pos hpos).mpr tendsto_natCast_atTop_atTop)
    intro k
    linarith only [(h k).1, Nat.cast_nonneg (α := ℝ) k]
  have upper : Tendsto (fun k => (6 + Scalar.log2 3) / a k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop high
  have err : Tendsto (fun k => (q k - s k) / a k) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    · intro k
      exact div_nonneg (h k).2.2.1 ((by positivity : 0 ≤ (2 * (k : ℝ) + 6) / 1656).trans (h k).1)
    · intro k
      exact div_le_div_of_nonneg_right (h k).2.2.2.le
        ((by positivity : 0 ≤ (2 * (k : ℝ) + 6) / 1656).trans (h k).1)
  have conv := (tendsto_const_nhds (x := (1 : ℝ))).sub err
  rw [sub_zero] at conv
  refine conv.congr fun k => ?_
  have hk : 0 < a k := lt_of_lt_of_le (by positivity) (h k).1
  rw [min_eq_left (h k).2.1, show a k + s k - q k = a k - (q k - s k) by ring,
      sub_div (a k) (q k - s k), div_self hk.ne']

end EntanglementCost

end

-- EntanglementCost.Local
/-!
# Local projective measurements and the convex roof

We keep the diagonal blocks unnormalized until the last step. A zero
block can be assigned any pure state, since it always has weight zero.
-/

noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy Channels EntropyMixtures
open scoped Matrix ComplexOrder

variable {A B C D F I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype I]

def flipState (ρ : DensityMatrix (A × B)) : DensityMatrix (B × A) :=
  ρ.reindex (Equiv.prodComm _ _)

theorem pure_flip {ρ : DensityMatrix (A × B)} (h : IsPure ρ) :
    IsPure (flipState ρ) ∧ (alice ρ).vonNeumann = (alice (flipState ρ)).vonNeumann := by
  obtain ⟨v,hv⟩ := h
  refine ⟨⟨v ∘ Prod.swap, ?_⟩,?_⟩
  · unfold flipState DensityMatrix.reindex
    change Matrix.reindex _ _ ρ.matrix = _
    rw [hv]
    rfl
  let M := coefficients v
  have hl : (alice ρ).matrix = M * Mᴴ := by
    ext i j
    simp only [alice, Matrix.sum_apply, Matrix.submatrix_apply, hv, Matrix.vecMulVec_apply,
      Pi.star_apply, M, coefficients, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have ht : (M * Mᴴ).trace = 1 := by rw [← hl, DensityMatrix.normalized]
  have a : alice ρ = bipartiteLeft M ht := DensityMatrix.ext hl
  have b : alice (flipState ρ) = (bipartiteRight M ht).conjugate := by
    apply DensityMatrix.ext
    ext i j
    simp only [alice, Matrix.sum_apply, Matrix.submatrix_apply, flipState, DensityMatrix.reindex,
      Matrix.reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, hv,
      Matrix.vecMulVec_apply, Pi.star_apply, bipartiteRight, DensityMatrix.conjugate,
      Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, M, coefficients]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [a,b,bipartite_physical_reductions_entropy_eq]
end EntanglementCost

end

-- EntanglementCost.Catalogue
noncomputable section
namespace EntanglementCost
open Nonadditivity Entropy ActualConsequences Channels EntropyMixtures
open scoped Matrix ComplexOrder Classical
/-- The normalized projection onto the Stinespring image of a given channel. -/
def channelState (T : FiniteQuantumChannel) : PairState where
  A := T.Output
  B := T.Environment
  state := projection T.channel

theorem channelState_flat (T : FiniteQuantumChannel) :
    IsFlat (channelState T).state (Fintype.card T.Input) := by
  let V := T.channel.stinespring
  have hi : Vᴴ * V = 1 := T.channel.stinespring_isometry
  refine ⟨V * Vᴴ, (Matrix.posSemidef_self_mul_conjTranspose V).isHermitian, ?_, ?_,
    projection_matrix T.channel⟩
  · change V * Vᴴ * (V * Vᴴ) = V * Vᴴ
    rw [Matrix.mul_assoc V Vᴴ, ← Matrix.mul_assoc Vᴴ, hi, Matrix.one_mul]
  · exact (Matrix.rank_self_mul_conjTranspose V).trans
      ((Matrix.rank_conjTranspose_mul_self V).symm.trans
        ((congrArg Matrix.rank hi).trans Matrix.rank_one))
end EntanglementCost

end


