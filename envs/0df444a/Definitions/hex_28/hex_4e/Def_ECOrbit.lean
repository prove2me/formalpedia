-- Prove2me | Definitions.hex_28.hex_4e.Def_ECOrbit
-- name    : ECOrbit
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T17:48:12.649497+00:00
-- url     : https://prove2.me/theorems/284e7e9f-7b9f-5b76-86b0-e7443a41da98
-- title:
--   Transferring the mask bound by Weyl covariance
-- statement:
--   A complete Weyl orbit averages to the maximally mixed input. Applying this identity before taking the supremum over codes bounds the fixed-weight mask capacity by the independent-mask capacity plus the cost of changing the mask law.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorems 2 and 3 (p. 3), 8 (p. 11) and 9 (p. 13). Supporting Lean modules include CapacityGap.NonadditiveEntropyOrbit, CapacityGap.NonadditiveEntropy, EntanglementCost.Catalogue.MaskOrbit, EntanglementCost.Catalogue.MaskTransfer. Channel lemmas adapted from J. Wang, Non-additivity-of-Classical-Capacities (54be0dc) and Holevo-Additivity-Gap (635aa93).

import Definitions.hex_6c.hex_bb.Def_ECMask
import Definitions.hex_7c.hex_91.Def_ECRegister

/- CapacityGap.NonadditiveEntropyOrbit -/
section
noncomputable section
namespace Nonadditivity.NonadditiveEntropy

open Finset Channels Entropy StateEnsembles
open scoped Classical Matrix Kronecker ComplexConjugate

variable {d e G H : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype e] [DecidableEq e] [Nonempty e]
  [Fintype G] [DecidableEq G] [Nonempty G]
  [Fintype H] [DecidableEq H] [Nonempty H]

variable {o k : Type*} [Fintype o] [DecidableEq o] [Nonempty o] [Fintype k]

/-- Kraus phases disappear on density matrices. Recording the stronger
Kraus-level relation makes covariance of tensor-product channels immediate. -/
def Covariant (T : KrausChannel d o k) (B : ErrorBasis d G) (V : G → unitary (Matrix o o ℂ)) :=
  ∀ a i, ∃ c : ℂ, Complex.normSq c = 1 ∧
    T.kraus i * (B.U a : Matrix d d ℂ) = c • ((V a : Matrix o o ℂ) * T.kraus i)

omit [Nonempty d] [Fintype G] [Nonempty G] [Nonempty o] in
theorem Covariant.output {T : KrausChannel d o k} {B : ErrorBasis d G} {V}
    (cov : Covariant T B V) (ρ : DensityMatrix d) (a : G) :
    T.output (ρ.unitaryConjugate (B.U a)) = (T.output ρ).unitaryConjugate (V a) := by
  apply DensityMatrix.ext
  change (∑ i, T.kraus i * ((B.U a : Matrix d d ℂ) * ρ.matrix * (B.U a : Matrix d d ℂ)ᴴ) *
      (T.kraus i)ᴴ) =
    (V a : Matrix o o ℂ) * (∑ i, T.kraus i * ρ.matrix * (T.kraus i)ᴴ) * (V a : Matrix o o ℂ)ᴴ
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨c, hc, eq⟩ := cov a i
  have step : T.kraus i * ((B.U a : Matrix d d ℂ) * ρ.matrix * (B.U a : Matrix d d ℂ)ᴴ) *
        (T.kraus i)ᴴ =
      (T.kraus i * (B.U a : Matrix d d ℂ)) * ρ.matrix * (T.kraus i * (B.U a : Matrix d d ℂ))ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [step, eq]
  have cancel : star c * c = 1 := by rw [mul_comm, Complex.star_def, Complex.mul_conj, hc]; norm_num
  simp only [Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul, smul_smul, cancel,
    one_smul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Even for nonuniform classical output flags, the twirled input maximizes
output entropy and each output orbit realizes its entropy deficit. -/
theorem Covariant.holevo_add_minimum {T : KrausChannel d o k} {B : ErrorBasis d G} {V}
    (cov : Covariant T B V) :
    T.holevo + T.minimumEntropy = (T.output (maximallyMixed d)).vonNeumann := by
  let w (_ : G) := 1 / (Fintype.card G : ℝ)
  have wpos : ∀ a, 0 ≤ w a := fun _ => by dsimp [w]; positivity
  have wsum : ∑ a, w a = 1 := by simp [w, Fintype.card_ne_zero]
  let S := (T.output (maximallyMixed d)).vonNeumann
  have orbit (ρ : DensityMatrix d) :
      (T.output ρ).vonNeumann ≤ S ∧ S - (T.output ρ).vonNeumann ≤ T.holevo := by
    let s a := T.output (ρ.unitaryConjugate (B.U a))
    have inRange a : s a ∈ T.outputs := ⟨_, rfl⟩
    have mean : DensityMatrix.mixture w wpos wsum s = T.output (maximallyMixed d) := by
      rw [← B.orbit_average ρ]
      apply DensityMatrix.ext
      change (∑ a, (w a : ℂ) • T.linearMap _) = T.linearMap (∑ a, (w a : ℂ) • _)
      simp only [map_sum, map_smul]
    have entropy a : (s a).vonNeumann = (T.output ρ).vonNeumann := by
      rw [show s a = _ from cov.output ρ a, DensityMatrix.unitaryConjugate_entropy]
    have signalSum : ∑ a, w a * (s a).vonNeumann = (T.output ρ).vonNeumann := by
      simp_rw [entropy]
      rw [← Finset.sum_mul, wsum, one_mul]
    have upper := EntropyMixtures.densityMatrix_mixture_entropy_concave w wpos wsum s
    rw [signalSum, mean] at upper
    refine ⟨upper, ?_⟩
    let E := Ensemble.ofFinite w wpos wsum s inRange
    have info := Ensemble.ofFinite_information w wpos wsum s inRange
    rw [signalSum, mean] at info
    exact info.symm.le.trans (le_csSup (information_bddAbove T.outputs) ⟨E, rfl⟩)
  have upper := FlagEntropy.range_holevo T T.minimumEntropy S (fun ρ =>
    ⟨minimumEntropy_le (show T.output ρ ∈ T.outputs from ⟨ρ, rfl⟩), (orbit ρ).1⟩)
  have lower : S - T.holevo ≤ T.minimumEntropy := by
    apply le_csInf (T.outputs_nonempty.image _)
    rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
    linarith only [(orbit ρ).2]
  change _ = S
  linarith

end Nonadditivity.NonadditiveEntropy
end
end

/- CapacityGap.NonadditiveEntropy -/
section
noncomputable section
namespace Nonadditivity.NonadditiveEntropy

open Channels Entropy
open scoped Classical Matrix Kronecker ComplexConjugate

variable {d e o v G H F k s : Type*} [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e] [Fintype o] [DecidableEq o] [Fintype v] [DecidableEq v]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype F] [DecidableEq F] [Fintype k] [Fintype s]

/-- Each displacement commutes up to a phase with every other displacement. -/
def CommutesUpToPhase (B : ErrorBasis d G) :=
  ∀ x a, ∃ c : ℂ, Complex.normSq c = 1 ∧
    (B.U x : Matrix d d ℂ) * (B.U a : Matrix d d ℂ) =
      c • ((B.U a : Matrix d d ℂ) * (B.U x : Matrix d d ℂ))

/-- The output action fixes the public record and displaces the quantum output. -/
def flaggedAction (F : Type*) [Fintype F] [DecidableEq F] (B : ErrorBasis d G) (a : G) :=
  BellTensor.tensorUnitary (1 : unitary (Matrix F F ℂ)) (B.U a)

private theorem selector_displacement (f : F) (U : unitary (Matrix d d ℂ)) :
    (selector (ι := d) f)ᴴ * (U : Matrix d d ℂ) =
      ((1 : Matrix F F ℂ) ⊗ₖ (U : Matrix d d ℂ)) * (selector (ι := d) f)ᴴ := by
  ext ⟨z,i⟩ j : 1
  by_cases hz : z = f
  · subst z
    simp [Matrix.mul_apply, selector, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq]
  · simp [Matrix.mul_apply, selector, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
      hz]

omit [Fintype G] in
theorem flagged_covariant (B : ErrorBasis d G) (comm : CommutesUpToPhase B)
    (w : k → ℝ) (hw : ∀ i, 0 ≤ w i) (wsum : ∑ i, w i = 1) (noise : k → G) (flag : k → F) :
    Covariant (Flagged.channel w hw wsum (fun i => B.U (noise i)) flag) B (flaggedAction F B) := by
  intro a i
  obtain ⟨c, hc, eq⟩ := comm (noise i) a
  refine ⟨c, hc, ?_⟩
  let E := (selector (ι := d) (flag i))ᴴ
  let q : ℂ := Real.sqrt (w i)
  have kt : (Flagged.channel w hw wsum (fun i => B.U (noise i)) flag).kraus i =
      q • (E * (B.U (noise i) : Matrix d d ℂ)) := Matrix.mul_smul _ _ _
  have shift : E * (B.U a : Matrix d d ℂ) =
      (flaggedAction F B a : Matrix (F × d) (F × d) ℂ) * E := selector_displacement _ _
  rw [kt, Matrix.smul_mul, Matrix.mul_assoc, eq, Matrix.mul_smul, ← Matrix.mul_assoc, shift,
    Matrix.mul_assoc, Matrix.mul_smul, smul_comm]
end Nonadditivity.NonadditiveEntropy
end
end

/- EntanglementCost.Catalogue.MaskOrbit -/
section
/-!
# The Bernoulli mask deficit

The uniform orbit of any input realizes its output entropy deficit as
Holevo information. This lets us use the capacity estimate for the
entire ordered catalogue without testing individual blocks.
-/
noncomputable section
namespace EntanglementCost.Catalogue
open Nonadditivity Channels Entropy NonadditiveEntropy PhysicalSprinkling
open scoped Matrix ComplexConjugate
variable {p m : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  (S : System p m d)

def Complete : Prop :=
  ∀ a b, ((S.U a : Matrix d d ℂ)ᴴ * S.U b).trace =
    if a = b then (Fintype.card d : ℂ) else 0

def basis (orth : Complete S) : ErrorBasis d (Fin m → ZMod p) where
  U := S.U
  index := Fintype.equivOfCardEq (by rw [Fintype.card_prod,S.card,pow_two])
  orth := orth

omit [Nonempty d] in
theorem commutes (orth : Complete S) : CommutesUpToPhase (basis S orth) := by
  intro x y
  obtain ⟨c,hc,hxy⟩ := S.mul x y
  obtain ⟨f,hf,hyx⟩ := S.mul y x
  refine ⟨c * conj f,by simp [Complex.normSq_mul,hc,hf],?_⟩
  have cancel : conj f * f = 1 := by rw [mul_comm,Complex.mul_conj,hf]; norm_num
  simp only [basis,hxy,hyx,add_comm y x,smul_smul,mul_assoc,cancel,mul_one]

theorem mask_orbit (orth : Complete S) (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ 1)
    (ρ : DensityMatrix d) :
    MaskDerivative.mean (deficit S ρ) r ≤ (Flagged.maskChannel r lo hi S.U).holevo := by
  let T := Flagged.maskChannel r lo hi S.U
  have cov : Covariant T (basis S orth) (flaggedAction (Fin m → Bool) (basis S orth)) := by
    apply flagged_covariant (basis S orth) (commutes S orth)
  have bound : T.minimumEntropy ≤ (T.output ρ).vonNeumann :=
    StateEnsembles.minimumEntropy_le (outputs:=T.outputs) ⟨ρ,rfl⟩
  let w (b : Fin m → Bool) := Tilt.maskMass r b
  have hw : ∀ b, 0 ≤ w b := by
    intro b
    exact Finset.prod_nonneg fun i _ => by split <;> linarith
  have hs : ∑ b, w b = 1 := by simpa [w,Tilt.maskMass] using Tilt.supportSurvival r (∅ : Finset (Fin m))
  have entropy (τ : DensityMatrix d) := FlagEntropy.entropy_of_flags w hw hs
    (state S τ) (T.output τ) (fun b => MaskAction.maskChannel_block r lo hi S.U b τ.matrix) (by
      intro f g ne i j
      simp only [T,KrausChannel.output_matrix,Flagged.maskChannel,Flagged.independentChannel,
        Flagged.channel_entry,if_neg ne])
  have mixed (b : Fin m → Bool) :
      (state S (maximallyMixed d) b).vonNeumann = Real.log (Fintype.card d) := by
    refine le_antisymm (DensityMatrix.vonNeumann_le_log_dim _) ?_
    have h := (MaskLipschitz.uniform_cost (fun y => S.U (MaskAction.erase b y)) (maximallyMixed d)).1
    rw [maximallyMixed_entropy] at h
    exact h
  have eq := cov.holevo_add_minimum
  rw [entropy] at bound eq
  simp only [mixed] at eq
  change (∑ b, w b * (Real.log (Fintype.card d) - (state S ρ b).vonNeumann)) ≤ T.holevo
  rw [show (∑ b, w b * (Real.log (Fintype.card d) - (state S ρ b).vonNeumann)) =
      (∑ b, w b * Real.log (Fintype.card d)) - ∑ b, w b * (state S ρ b).vonNeumann by
    simp only [mul_sub,Finset.sum_sub_distrib]]
  linarith only [eq,bound]

end EntanglementCost.Catalogue
end
end

/- EntanglementCost.Catalogue.MaskTransfer -/
section
/-! Passing from the Bernoulli mask to a uniform mask of fixed size.
The entropy comparison is applied before the supremum over codes. -/
noncomputable section
namespace EntanglementCost.Catalogue
open Nonadditivity Channels Entropy PhysicalSprinkling ActualConsequences
open DeterministicCatalogue RegularizedHolevo BlockCoordinates Operational Finset
open scoped Matrix
variable {p m w : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  (S : System p m d)

omit [Nonempty d] in
theorem power_complete (orth : Complete S) (n : ℕ) :
    Complete (productSystem (fun _ : Fin n => S)) := by
  intro v w
  change ((Moment.blockTensor (fun i => (S.U (blocks n m v i)).val))ᴴ *
    Moment.blockTensor (fun i => (S.U (blocks n m w i)).val)).trace = _
  rw [tensor_adjoint,BlockWeyl.tensor_mul,tensor_trace]
  unfold Complete at orth
  simp_rw [orth]
  by_cases e : v = w
  · simp [e]
  · obtain ⟨j,hj⟩ : ∃ j, blocks n m v j ≠ blocks n m w j := by
      by_contra! h
      exact e ((blocks n m).injective (funext h))
    rw [if_neg e]
    exact prod_eq_zero (mem_univ j) (if_neg hj)

theorem mask_transfer (orth : Complete S) {l : ℝ} (hl : l ∈ Set.Icc (0:ℝ) 1)
    (hw : w ≤ m) (hr : |(w:ℝ)-m*l| ≤ 1) :
    let P := FiniteQuantumChannel.ofKraus (Flagged.maskChannel l hl.1 hl.2 S.U)
    let T := FiniteQuantumChannel.ofKraus (Masks.fixed hw S.U)
    T.regularizedHolevo * Real.log 2 ≤ P.regularizedHolevo * Real.log 2 +
      Real.sqrt (m/4+1) * Real.log p := by
  intro P T
  apply Dilation.cap_of_block_bounds
  intro n
  let U := Flagged.maskChannel l hl.1 hl.2 S.U
  let t : ProductTable (blockChannel P n) (fun _ : Fin (n+1) => U) :=
    ⟨TensorFlags.tuple _ n,TensorFlags.tuple _ n,TensorFlags.tuple _ n,TensorFlags.tensor_kraus U n⟩
  let R := productSystem (fun _ : Fin (n+1) => S)
  have eq := (tableRelabel t (maskTable l hl.1 hl.2 (fun _ : Fin (n+1) => S))).chi_eq
  change (positiveTensorPower U n).holevo / Real.log 2 =
    (Flagged.maskChannel l hl.1 hl.2 R.U).holevo / Real.log 2 at eq
  have h := mul_le_mul_of_nonneg_right (P.normalizedPowerHolevo_le_regularized n) Scalar.log_two_pos.le
  change (positiveTensorPower U n).holevo / Real.log 2 / (n+1:ℕ) * Real.log 2 ≤ _ at h
  rw [eq,div_mul_eq_mul_div,div_mul_cancel₀ _ Scalar.log_two_pos.ne',div_le_iff₀ (by positivity)] at h
  change (positiveTensorPower (Masks.fixed hw S.U) n).holevo / Real.log 2 / (n+1:ℕ) * Real.log 2 ≤ _
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ Scalar.log_two_pos.ne',div_le_iff₀ (by positivity)]
  refine (Masks.fixed_rate hl hw hr S n _ (fun ρ =>
    (mask_orbit R (power_complete S orth _) l hl.1 hl.2 ρ).trans h)).trans_eq ?_
  ring

end EntanglementCost.Catalogue
end
end


