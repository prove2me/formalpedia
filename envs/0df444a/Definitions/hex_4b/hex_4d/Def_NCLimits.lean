-- Prove2me | Definitions.hex_4b.hex_4d.Def_NCLimits
-- name    : NCLimits
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:12:07.204456+00:00
-- url     : https://prove2.me/theorems/4b4ddf0b-e073-5e6b-b388-a7ea5990aa48
-- title:
--   The least exponential base and the entropy bound
-- statement:
--   Products of Schmidt witnesses give supermultiplicative overlaps. Their normalized roots converge to the supremum, so an eventual exponential estimate implies a bound at every positive length. A projection onto the range of a channel isometry gives the same overlap as the spectral optimization.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Advances.Decay.Product, Advances.Decay.Limit, Advances.Decay.PolynomialExpansion, Advances.Decay.PolynomialOperator.

import Definitions.hex_1f.hex_2a.Def_NCPolynomials
import Definitions.hex_66.hex_80.Def_NCInterfaces
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- Advances.Decay.Product -/
section
/-! # Tensoring spectral witnesses

Spectral projections give lower bounds without choosing any ordering of
eigenvalues. This also handles degeneracies after reindexing a tensor power.
-/
noncomputable section
namespace Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo Finset
open scoped Matrix Kronecker
open Schmidt

variable {I O K J P L : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P] [Fintype L]
  {N : KrausChannel I O K} {M : KrausChannel J P L}

omit [DecidableEq O] [DecidableEq P] in
private theorem trace_relabel (e : O ≃ P) (A : Matrix O O ℂ) :
    (A.submatrix e.symm e.symm).trace = A.trace :=
  e.symm.sum_comp fun i => A i i

theorem mass_relabel_le [Nonempty I] (e : Channel.Relabel N M) (d : ℕ) :
    maxMass N d ≤ maxMass M d := by
  apply maxMass_le
  intro v hv s hs
  let ρ := N.output (pureState v hv)
  let u : J → ℂ := v ∘ e.input.symm
  have hu : ∑ j, Complex.normSq (u j) = 1 :=
    (e.input.symm.sum_comp (fun i => Complex.normSq (v i))).trans hv
  have hu' : M.output (pureState u hu) = ρ.reindex e.output := by
    have hh : pureState u hu = (pureState v hv).reindex e.input := DensityMatrix.ext rfl
    rw [hh, e.state]
  obtain ⟨A,hA,ha,ht,_,hw⟩ := spectral_cut_trace ρ s
  let B := A.submatrix e.output.symm e.output.symm
  have hB : B.IsHermitian := hA.submatrix _
  have hb : B * B = B := by
    unfold B
    rw [Matrix.submatrix_mul_equiv, ha]
  have ht' : B.trace = s.card := (trace_relabel e.output A).trans ht
  obtain ⟨t,he,hw'⟩ := projection_weight (M.output (pureState u hu)) B hB hb s.card
    ((card_le_univ s).trans_eq (Fintype.card_congr e.output)) ht'
  apply le_trans _ (mass_le_maxMass M d _ hu t (he.le.trans hs))
  rw [hu'] at hw'
  change ((A.submatrix e.output.symm e.output.symm) *
    (ρ.matrix.submatrix e.output.symm e.output.symm)).trace.re ≤ _ at hw'
  rw [Matrix.submatrix_mul_equiv, trace_relabel, hw, Complex.ofReal_re] at hw'
  rwa [hu']

theorem mass_relabel [Nonempty I] [Nonempty J] (e : Channel.Relabel N M) (d : ℕ) :
    maxMass N d = maxMass M d := le_antisymm (mass_relabel_le e d) (mass_relabel_le e.symm d)

private theorem tensor_mass_witness (v : I → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
    (w : J → ℂ) (hw : ∑ i, Complex.normSq (w i) = 1)
    (s : Finset O) (t : Finset P) (b : ℕ) (h : s.card * t.card ≤ b) :
    (∑ i ∈ s, (N.output (pureState v hv)).weights i) *
    (∑ j ∈ t, (M.output (pureState w hw)).weights j) ≤ maxMass (N.tensor M) b := by
  let ρ := N.output (pureState v hv)
  let σ := M.output (pureState w hw)
  let u : I × J → ℂ := fun ij => v ij.1 * w ij.2
  have hu : ∑ i, Complex.normSq (u i) = 1 := by
    simp only [u,Fintype.sum_prod_type,map_mul, ← mul_sum, hw, mul_one,hv]
  have hu' : (N.tensor M).output (pureState u hu) = ρ.tensor σ := by
    have hh : pureState u hu = (pureState v hv).tensor (pureState w hw) := by
      apply DensityMatrix.ext
      ext i j : 1
      simp only [DensityMatrix.tensor_matrix, pureState, u, Matrix.kroneckerMap_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, star_mul]
      ring
    rw [hh, KrausChannel.tensor_output]
  obtain ⟨A,hA,ha,hta,_,hwa⟩ := spectral_cut_trace ρ s
  obtain ⟨B,hB,hb,htb,_,hwb⟩ := spectral_cut_trace σ t
  have hH : (A ⊗ₖ B).IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_kronecker,hA.eq,hB.eq]
  have hI : A ⊗ₖ B * A ⊗ₖ B = A ⊗ₖ B := by rw [← Matrix.mul_kronecker_mul,ha,hb]
  have hT : (A ⊗ₖ B).trace = (↑(s.card*t.card:ℕ):ℂ) := by
    rw [Matrix.trace_kronecker,hta,htb,Nat.cast_mul]
  obtain ⟨r,he,hw'⟩ := projection_weight (ρ.tensor σ) _ hH hI _ (by
      rw [Fintype.card_prod]; exact Nat.mul_le_mul (card_le_univ s) (card_le_univ t)) hT
  apply le_trans _ (mass_le_maxMass (N.tensor M) b _ hu r (he.le.trans h))
  rw [hu']
  rw [DensityMatrix.tensor_matrix, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    hwa,hwb,← Complex.ofReal_mul, Complex.ofReal_re] at hw'
  exact hw'

theorem tensor_mass [Nonempty I] [Nonempty J] (d e b : ℕ) (he : 0 < e) (hb : d*e ≤ b) :
    maxMass N d * maxMass M e ≤ maxMass (N.tensor M) b := by
  apply (le_div_iff₀ (maxMass_pos M e he)).mp
  apply maxMass_le
  intro v hv s hs
  rw [le_div_iff₀ (maxMass_pos M e he), mul_comm]
  have hp := sum_nonneg (s := s) fun i _ => (N.output (pureState v hv)).weights_nonneg i
  rcases hp.eq_or_lt with hz | hpos
  · rw [← hz, mul_zero]
    simpa using mass_le_maxMass (N.tensor M) b _
      (basis_unit (Classical.arbitrary (I × J))) ∅ (by simp)
  apply (le_div_iff₀ hpos).mp
  apply maxMass_le
  intro w hw t ht
  rw [le_div_iff₀ hpos, mul_comm]
  exact tensor_mass_witness v hv w hw s t b ((Nat.mul_le_mul hs ht).trans hb)

theorem overlap_mul (T : Channel) (R : ℝ) (hR : 0 ≤ R) (m n : ℕ) :
    overlap T R m * overlap T R n ≤ overlap T R (m+n+1) := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  unfold overlap
  rw [mass_relabel (Channel.split T.kraus m n)]
  apply tensor_mass _ _ _ (rankBudget_pos R n)
  unfold rankBudget
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_floor
  rw [Nat.cast_add]
  apply le_trans (add_le_add (Nat.floor_le (by positivity : 0 ≤ (↑(m+1:ℕ):ℝ)*R))
    (Nat.floor_le (by positivity : 0 ≤ (↑(n+1:ℕ):ℝ)*R)))
  push_cast
  exact le_of_eq (by ring)

theorem overlap_power (T : Channel) (R : ℝ) (m n : ℕ) :
    overlap (T.power m) ((↑(m+1:ℕ):ℝ)*R) n = overlap T R (Channel.grouped m n) := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let _ : NeZero (T.power m).input := ⟨(T.power m).input_pos.ne'⟩
  unfold overlap
  rw [mass_relabel (T.regroup m n)]
  unfold rankBudget
  rw [Channel.grouped_succ, Nat.cast_mul, mul_assoc, mul_left_comm]

end Noncomputability.Advances
end
end

/- Advances.Decay.Limit -/
section
/-! # A single exponential bound at every blocklength

Fekete's lemma applied to the negative logarithm gives the limit of
the roots and upgrades any eventual geometric bound to all lengths.
-/
noncomputable section
namespace Noncomputability.Advances
open Filter Topology

variable (T : Channel) (R : ℝ)

theorem root_pos (n : ℕ) : 0 < rootOverlap T R n :=
  Real.rpow_pos_of_pos (overlap_pos T R n) _

theorem root_le_one (n : ℕ) : rootOverlap T R n ≤ 1 :=
  Real.rpow_le_one (overlap_pos T R n).le (overlap_le_one T R n) (by positivity)

theorem root_le_base (n : ℕ) : rootOverlap T R n ≤ Lambda T R :=
  le_csSup (show BddAbove (Set.range (rootOverlap T R)) from
    ⟨1, by rintro _ ⟨m,rfl⟩; exact root_le_one T R m⟩) (Set.mem_range_self n)

theorem base_pos : 0 < Lambda T R := (root_pos T R 0).trans_le (root_le_base T R 0)

theorem base_le_one : Lambda T R ≤ 1 := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  exact root_le_one T R n

theorem root_pow (n : ℕ) : (rootOverlap T R n)^(n+1) = overlap T R n := by
  unfold rootOverlap
  rw [← Real.rpow_natCast, ← Real.rpow_mul (overlap_pos T R n).le,
    inv_mul_cancel₀ (by positivity), Real.rpow_one]

theorem overlap_le_pow (n : ℕ) : overlap T R n ≤ (Lambda T R)^(n+1) := by
  rw [← root_pow]
  exact pow_le_pow_left₀ (root_pos T R n).le (root_le_base T R n) _

theorem root_le_of_pow {n : ℕ} {b : ℝ} (hb : 0 ≤ b) (h : overlap T R n ≤ b^(n+1)) :
    rootOverlap T R n ≤ b := by
  by_contra! he
  exact (pow_lt_pow_left₀ he hb (Nat.succ_ne_zero n)).not_ge ((root_pow T R n).le.trans h)

private def loss : ℕ → ℝ
  | 0 => 0
  | n+1 => -Real.log (overlap T R n)

private theorem loss_subadditive (hR : 0 ≤ R) : Subadditive (loss T R) := by
  intro m n
  cases m with
  | zero => simp [loss]
  | succ m =>
    cases n with
    | zero => simp [loss]
    | succ n =>
      rw [Nat.succ_add,loss,loss,loss]
      have h := Real.log_le_log (mul_pos (overlap_pos T R m) (overlap_pos T R n))
        (overlap_mul T R hR m n)
      rw [Real.log_mul (overlap_pos T R m).ne' (overlap_pos T R n).ne'] at h
      rw [← Nat.add_assoc]
      linarith

theorem root_limit (hR : 0 ≤ R) : Tendsto (rootOverlap T R) atTop (𝓝 (Lambda T R)) := by
  have hs := loss_subadditive T R hR
  have hb : BddBelow (Set.range fun n => loss T R n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_ | n,rfl⟩
    · simp [loss]
    · exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos
        (overlap_pos T R n).le (overlap_le_one T R n))) (by positivity)
  have he (n : ℕ) : rootOverlap T R n = Real.exp (-(loss T R (n+1) / (↑(n+1:ℕ):ℝ))) := by
    rw [rootOverlap,Real.rpow_def_of_pos (overlap_pos T R n),loss,neg_div,neg_neg,div_eq_mul_inv]
  have ht : Tendsto (rootOverlap T R) atTop (𝓝 (Real.exp (-hs.lim))) :=
    (Real.continuous_exp.continuousAt.tendsto.comp ((hs.tendsto_lim hb).comp (tendsto_add_atTop_nat 1)).neg).congr fun n => (he n).symm
  have eq : Lambda T R = Real.exp (-hs.lim) := by
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
      (le_of_tendsto' ht (root_le_base T R))
    rintro _ ⟨n,rfl⟩
    rw [he,Real.exp_le_exp,neg_le_neg_iff]
    exact hs.lim_le_div hb (n := n+1) (by omega)
  rwa [eq]

theorem base_le_eventual (hR : 0 ≤ R) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ᶠ n : ℕ in atTop, overlap T R n ≤ b^(n+1)) : Lambda T R ≤ b :=
  le_of_tendsto (root_limit T R hR) (h.mono fun _ h => root_le_of_pow T R hb h)

theorem rational_decay_iff : RationalDecay T R ↔ Lambda T R < 1 := by
  constructor
  · rintro ⟨b,hb,hb',hw⟩
    refine lt_of_le_of_lt (b := (b:ℝ)) (csSup_le (Set.range_nonempty _) ?_) (by exact_mod_cast hb')
    rintro _ ⟨n,rfl⟩
    exact root_le_of_pow T R (by positivity) (hw n)
  · intro h
    obtain ⟨b,hb,hb'⟩ := exists_rat_btwn h
    have h0 := base_pos T R
    exact ⟨b,by exact_mod_cast h0.trans hb,by exact_mod_cast hb',
      fun n => (overlap_le_pow T R n).trans (pow_le_pow_left₀ h0.le hb.le _)⟩

theorem base_power (hR : 0 ≤ R) (m : ℕ) :
    Lambda (T.power m) ((↑(m+1:ℕ):ℝ)*R) = (Lambda T R)^(m+1) := by
  have t := ((root_limit T R hR).comp (Channel.grouped_tendsto m)).pow (m+1)
  refine tendsto_nhds_unique (root_limit _ _ (by positivity)) (t.congr fun n => ?_)
  change (rootOverlap T R (Channel.grouped m n))^(m+1) = rootOverlap _ _ n
  apply (pow_left_inj₀ (by exact pow_nonneg (root_pos _ _ _).le _) (root_pos _ _ _).le
    (Nat.succ_ne_zero n)).mp
  rw [← pow_mul, ← Channel.grouped_succ, root_pow, root_pow, overlap_power]

end Noncomputability.Advances
end
end


/- Advances.Decay.PolynomialExpansion -/
section
/-!
# From the grid polynomial to products on low-cardinality subsets

The r-th forward difference at zero is the coefficient of every r-element
subset. The expansion uses only distributivity, so it holds for any matrix P.
-/

noncomputable section
namespace Noncomputability.Advances
open Polynomial Finset
open scoped Matrix

variable {E B : Type} [DecidableEq E] [DecidableEq B] {n : ℕ}

namespace WordExpansion

private def coefficient : ℕ → ℝ[X] → ℝ
  | 0, p => p.eval 0
  | k+1, p => coefficient k (taylor 1 p - p)

private lemma expand (T : Finset (Fin n)) (p : ℝ[X]) :
    p.eval (T.card : ℝ) = ∑ S ∈ T.powerset, coefficient S.card p := by
  induction T using Finset.induction_on generalizing p with
  | empty => simp [coefficient]
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi, sum_powerset_insert hi, ← ih p]
    have he : ∑ S ∈ T.powerset, coefficient (insert i S).card p =
        (taylor 1 p - p).eval (T.card : ℝ) := by
      rw [ih (taylor 1 p - p)]
      refine sum_congr rfl fun S hS => ?_
      rw [card_insert_of_notMem (fun h => hi (mem_powerset.mp hS h)), coefficient]
    rw [he, eval_sub, taylor_apply, eval_comp, eval_add, eval_X, eval_C, Nat.cast_succ]
    ring

private lemma vanish (k : ℕ) (p : ℝ[X]) (h : p.natDegree < k) :
    coefficient k p = 0 := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rw [coefficient]
    cases k with
    | zero =>
      have h0 : p.natDegree = 0 := by omega
      rw [eq_C_of_natDegree_eq_zero h0, coefficient, eval_sub, taylor_apply, eval_comp,
        eval_C, eval_C, sub_self]
    | succ k =>
      apply ih
      suffices (taylor 1 p - p).natDegree ≤ k by omega
      refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      rw [coeff_sub]
      rcases (show p.natDegree ≤ i by omega).eq_or_lt with heq | h'
      · rw [← heq, coeff_taylor_natDegree, coeff_natDegree, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt h',
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; exact h'), sub_self]

private lemma split_product (S : Finset (Fin n)) (f g : Fin n → ℂ) :
    (∏ i, if i ∈ S then f i else f i + g i) =
      ∑ T : Finset (Fin n), if S ⊆ T then (∏ i, if i ∈ T then f i else g i) else 0 := by
  let h (i : Fin n) := if i ∈ S then 0 else g i
  calc
    _ = ∏ i, (f i + h i) := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [h, hi]
    _ = _ := by
      rw [Fintype.prod_add]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T
      · rw [if_pos hST, ← prod_mul_prod_compl T]
        congr 1
        · exact prod_congr rfl fun i hi => (if_pos hi).symm
        · refine prod_congr rfl fun i hi => ?_
          have ht := mem_compl.mp hi
          rw [if_neg ht]
          exact if_neg fun h' => ht (hST h')
      · obtain ⟨i, hi, ht⟩ := not_subset.mp hST
        rw [if_neg hST, prod_eq_zero (mem_compl.mpr ht) (show h i = 0 from if_pos hi),
          mul_zero]

end WordExpansion

open WordExpansion

theorem pattern_eq_sum_layer (P : Matrix (E × B) (E × B) ℂ) (S : Finset (Fin n)) :
    pattern (1 - P) S = ∑ T : Finset (Fin n), if S ⊆ T then layer P T else 0 := by
  ext x y
  let f (i : Fin n) := (1 - P) (x.1 i, x.2 i) (y.1 i, y.2 i)
  let g (i : Fin n) := P (x.1 i, x.2 i) (y.1 i, y.2 i)
  calc
    _ = ∏ i, if i ∈ S then f i else f i + g i := by
      simp only [pattern, wordMatrix, Matrix.of_apply]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S <;> simp [hi, f, g]
    _ = _ := by
      rw [split_product, Matrix.sum_apply]
      refine sum_congr rfl fun T _ => ?_
      split
      · simp only [layer, wordMatrix, Matrix.of_apply]
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ T <;> simp [hi, f, g]
      · rfl

/-- The filter is a linear combination of products acting on at most s sites. -/
theorem wordFilter_expansion {s : ℕ} (P : Matrix (E × B) (E × B) ℂ)
    (p : ℝ[X]) (hp : p.natDegree ≤ s) :
    ∃ c : Finset (Fin n) → ℂ, wordFilter (n := n) P p =
      ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ s),
        c S • pattern (1-P) S := by
  let c (S : Finset (Fin n)) := (coefficient S.card p : ℂ)
  refine ⟨c, ?_⟩
  calc
    _ = ∑ T : Finset (Fin n), ∑ S : Finset (Fin n),
        c S • (if S ⊆ T then layer P T else 0) := by
      unfold wordFilter
      refine sum_congr rfl fun T _ => ?_
      rw [WordExpansion.expand, Complex.ofReal_sum, Finset.sum_smul,
        show T.powerset = univ.filter (fun S => S ⊆ T) by ext; simp,
        sum_filter]
      refine sum_congr rfl fun S _ => ?_
      by_cases h : S ⊆ T <;> simp [h, c]
    _ = ∑ S : Finset (Fin n), c S • pattern (1-P) S := by
      rw [sum_comm]
      simp only [pattern_eq_sum_layer, Finset.smul_sum]
    _ = _ := by
      rw [sum_filter]
      refine sum_congr rfl fun S _ => ?_
      split
      · rfl
      · simp [c, vanish S.card p (by omega)]

end Noncomputability.Advances
end
end

/- Advances.Decay.PolynomialOperator -/
section
/-!
# Spectral layers of a tensor product of projections

The projections onto fixed subsets of failed sites split the identity.
The polynomial filter and its error relative to the all-pass projection
act as scalars on each summand.
-/

noncomputable section
namespace Noncomputability.Advances
open Polynomial Finset
open scoped Matrix

variable {E B : Type} {n : ℕ}

/-- Hermitian local factors give a Hermitian product in the grouped bases. -/
theorem wordMatrix_isHermitian (F : Fin n → Matrix (E × B) (E × B) ℂ)
    (hF : ∀ i, (F i).IsHermitian) : (wordMatrix F).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  simp only [wordMatrix, Matrix.of_apply, star_prod]
  exact prod_congr rfl fun i _ => (hF i).apply _ _

theorem wordMatrix_mul [Fintype E] [Fintype B]
    (F G : Fin n → Matrix (E × B) (E × B) ℂ) :
    wordMatrix F * wordMatrix G = wordMatrix fun i => F i * G i := by
  ext x y
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => E) (fun _ => B)
  simp only [wordMatrix, Matrix.mul_apply, Matrix.of_apply]
  rw [← e.sum_comp, Fintype.prod_sum]
  exact sum_congr rfl fun z _ => (prod_mul_distrib).symm

private lemma wordMatrix_zero (F : Fin n → Matrix (E × B) (E × B) ℂ)
    (i : Fin n) (hi : F i = 0) : wordMatrix F = 0 := by
  ext x y
  exact prod_eq_zero (mem_univ i) (by rw [hi]; rfl)

variable [DecidableEq E] [DecidableEq B]

theorem wordMatrix_one :
    wordMatrix (n := n) (fun _ => (1 : Matrix (E × B) (E × B) ℂ)) = 1 := by
  ext x y
  simp only [wordMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · simp [h]
  · rw [if_neg h]
    have hw : ∃ i, (x.1 i, x.2 i) ≠ (y.1 i, y.2 i) := by
      by_contra! he
      exact h (Prod.ext (funext fun i => congrArg Prod.fst (he i))
        (funext fun i => congrArg Prod.snd (he i)))
    obtain ⟨i, hi⟩ := hw
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem layer_empty (P : Matrix (E × B) (E × B) ℂ) :
    layer P (∅ : Finset (Fin n)) = wordMatrix (n := n) (fun _ => P) := by
  simp only [layer, notMem_empty, if_false]

theorem layer_isHermitian (P : Matrix (E × B) (E × B) ℂ) (hP : P.IsHermitian)
    (S : Finset (Fin n)) : (layer P S).IsHermitian := by
  apply wordMatrix_isHermitian
  intro i
  split
  · exact Matrix.isHermitian_one.sub hP
  · exact hP

theorem sum_layer (P : Matrix (E × B) (E × B) ℂ) :
    ∑ S : Finset (Fin n), layer P S = 1 := by
  simpa [pattern, wordMatrix_one] using
    (pattern_eq_sum_layer P (∅ : Finset (Fin n))).symm

variable [Fintype E] [Fintype B]

/-- Different layers are orthogonal and every layer is idempotent. -/
theorem layer_mul_layer (P : Matrix (E × B) (E × B) ℂ) (hi : P * P = P)
    (S T : Finset (Fin n)) :
    layer P S * layer P T = if S = T then layer P S else 0 := by
  unfold layer
  rw [wordMatrix_mul]
  split
  next h =>
    subst T
    apply congrArg wordMatrix
    funext i
    split
    · rw [sub_mul, one_mul, mul_sub, mul_one, hi, sub_self, sub_zero]
    · exact hi
  next h =>
    have hw : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra! he
      exact h (Finset.ext he)
    obtain ⟨i, hd⟩ := hw
    apply wordMatrix_zero _ i
    by_cases hS : i ∈ S
    · have ht : i ∉ T := fun ht => hd (iff_of_true hS ht)
      rw [if_pos hS, if_neg ht, sub_mul, one_mul, hi, sub_self]
    · have ht : i ∈ T := by by_contra ht; exact hd (iff_of_false hS ht)
      rw [if_neg hS, if_pos ht, mul_sub, mul_one, hi, sub_self]

private lemma sq_norm_as_dot {ι : Type} [Fintype ι] (x : ι → ℂ) :
    ∑ i, ‖x i‖ ^ 2 = (star x ⬝ᵥ x).re := by
  rw [dotProduct, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Parseval's identity for the layer decomposition. -/
theorem layer_parseval (P : Matrix (E × B) (E × B) ℂ) (hP : P.IsHermitian)
    (hi : P * P = P) (y : PairWords E B n → ℂ) :
    ∑ S : Finset (Fin n), ∑ i, ‖(layer P S *ᵥ y) i‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
  calc
    _ = ∑ S : Finset (Fin n), (star y ⬝ᵥ layer P S *ᵥ y).re := by
      refine sum_congr rfl fun S _ => ?_
      rw [sq_norm_as_dot, Matrix.star_mulVec, (layer_isHermitian P hP S).eq,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, layer_mul_layer P hi, if_pos rfl]
    _ = _ := by
      rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, sum_layer,
        Matrix.one_mulVec, sq_norm_as_dot]

theorem layer_mul_wordFilter (P : Matrix (E × B) (E × B) ℂ) (hi : P * P = P)
    (S : Finset (Fin n)) (p : ℝ[X]) :
    layer P S * wordFilter P p = ((p.eval (S.card : ℝ) : ℝ) : ℂ) • layer P S := by
  rw [wordFilter, Matrix.mul_sum, sum_eq_single S]
  · rw [Matrix.mul_smul, layer_mul_layer P hi, if_pos rfl]
  · intro T _ ht
    rw [Matrix.mul_smul, layer_mul_layer P hi, if_neg (Ne.symm ht), smul_zero]
  · simp

private lemma layer_error (P : Matrix (E × B) (E × B) ℂ) (hi : P * P = P)
    (p : ℝ[X]) (S : Finset (Fin n)) (y : PairWords E B n → ℂ) :
    layer P S *ᵥ (wordFilter P p *ᵥ y - wordMatrix (fun _ => P) *ᵥ y) =
      ((p.eval (S.card : ℝ) - (if S.card = 0 then 1 else 0) : ℝ) : ℂ) •
        (layer P S *ᵥ y) := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    layer_mul_wordFilter P hi, ← layer_empty, layer_mul_layer P hi, Matrix.smul_mulVec,
    Complex.ofReal_sub, sub_smul]
  by_cases hs : S = ∅ <;> simp [hs]

/-- A uniform scalar error estimate on the grid gives the same operator estimate. -/
theorem wordFilter_error (P : Matrix (E × B) (E × B) ℂ) (hP : P.IsHermitian)
    (hi : P * P = P) (p : ℝ[X]) (δ : ℝ)
    (hδ : ∀ i : ℕ, i ≤ n → ((if i = 0 then 1 else 0 : ℝ) - p.eval (i : ℝ)) ^ 2 ≤ δ)
    (y : PairWords E B n → ℂ) :
    ∑ i, ‖(wordFilter P p *ᵥ y) i - (wordMatrix (fun _ => P) *ᵥ y) i‖ ^ 2 ≤
      δ * ∑ i, ‖y i‖ ^ 2 := by
  change ∑ i, ‖(wordFilter P p *ᵥ y - wordMatrix (fun _ => P) *ᵥ y) i‖ ^ 2 ≤ _
  rw [← layer_parseval P hP hi, ← layer_parseval P hP hi y, Finset.mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [layer_error P hi, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    sub_sq_comm]
  exact mul_le_mul_of_nonneg_right (hδ S.card (by simpa using S.card_le_univ))
    (sq_nonneg _)

/-- The operator approximation is uniform over input vectors, including vectors
entangled across uses. -/
theorem wordFilter_exponential (P : Matrix (E × B) (E × B) ℂ) (hP : P.IsHermitian)
    (hi : P * P = P) (n : ℕ) (v : ℝ) (hn : 0 < n) (hv : 0 ≤ v) (hv' : v < 1) :
    ∃ p : ℝ[X], p.natDegree ≤ ⌊v * (n : ℝ)⌋₊ ∧ ∀ y : PairWords E B n → ℂ,
      ∑ i, ‖(wordFilter P p *ᵥ y) i - (wordMatrix (fun _ => P) *ᵥ y) i‖ ^ 2 ≤
        Real.exp (-(n : ℝ) * v ^ 2 / 2) * ∑ i, ‖y i‖ ^ 2 := by
  obtain ⟨p, hp, hδ⟩ := discrete_projection_exponential n v hn hv hv'
  exact ⟨p, hp, wordFilter_error P hP hi p _ hδ⟩

end Noncomputability.Advances
end
end

/- Advances.Decay.Dilation -/
section
/-! # The rational projection problem and the spectral overlap -/
noncomputable section
namespace Noncomputability.Advances
open Finset
open scoped Matrix

theorem uniform_iff (T : Channel) (R b : ℝ) :
    UniformBound (rangeProj T) R b ↔ Lambda T R ≤ b := by
  constructor
  · rintro ⟨hb, hall⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    exact root_le_of_pow T R hb ((overlap_le_iff T R n _ (pow_nonneg hb _)).mpr (hall n))
  · intro h
    have hb := (base_pos T R).le.trans h
    refine ⟨hb,fun n => (overlap_le_iff T R n _ (pow_nonneg hb _)).mp ?_⟩
    exact (overlap_le_pow T R n).trans (pow_le_pow_left₀ (base_pos T R).le h _)

theorem projection_formula (T : Channel) (R : ℝ) :
    let V : Matrix (Fin T.output × Fin T.env) (Fin T.input) ℂ :=
      Matrix.of fun p i => T.kraus.kraus p.2 p.1 i
    projectionBase (V * Vᴴ) R = Lambda T R := by
  change sInf {b | UniformBound (rangeProj T) R b} = Lambda T R
  have he : {b | UniformBound (rangeProj T) R b} = Set.Ici (Lambda T R) :=
    Set.ext fun b => uniform_iff T R b
  rw [he,csInf_Ici]

theorem projection_unit {d e : ℕ} {P : Bipartite d e} (hP : P.IsHermitian)
    (hi : P * P = P) (R : ℝ) : UniformBound P R 1 := by
  refine ⟨zero_le_one,fun n y hy _ => ?_⟩
  simp only [Complex.normSq_eq_norm_sq] at hy ⊢
  rw [one_pow, ← hy, ← layer_parseval P hP hi y, ← layer_empty]
  exact single_le_sum (f := fun S : Finset (Fin (n+1)) => ∑ i, ‖(layer P S *ᵥ y) i‖ ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ ∅)

theorem projection_bounds {d e : ℕ} {P : Bipartite d e} (hP : P.IsHermitian)
    (hi : P * P = P) (R : ℝ) : 0 ≤ projectionBase P R ∧ projectionBase P R ≤ 1 := by
  have h : 1 ∈ {b | UniformBound P R b} := projection_unit hP hi R
  have lb : 0 ∈ lowerBounds {b | UniformBound P R b} := fun _ hb => hb.1
  exact ⟨le_csInf ⟨_,h⟩ lb,csInf_le ⟨_,lb⟩ h⟩

theorem rangeProj_ne_zero (T : Channel) : rangeProj T ≠ 0 := by
  intro h
  have hx : (stinespring T)ᴴ * rangeProj T * stinespring T = 1 := by
    rw [rangeProj, ← Matrix.mul_assoc, stinespring_isometry, Matrix.one_mul,
      stinespring_isometry]
  rw [h,Matrix.mul_zero, Matrix.zero_mul] at hx
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  exact zero_ne_one hx

end Noncomputability.Advances
end
end

/- Advances.Decay.PolynomialRank -/
section
/-!
# Counting operator strings of bounded weight

This is the cardinality estimate used after expanding the polynomial
projection filter on the smaller tensor factor in Section VIII.
-/

noncomputable section

namespace Noncomputability.Advances
open Finset

private lemma weighted_sum (n : ℕ) (z t v : ℝ)
    (hz : 0 < z) (ht : 0 < t) (ht' : t ≤ 1) (hv : 0 < v) (hv' : v < 1) :
    (∑ i ∈ range (⌊v*n⌋₊+1), (n.choose i : ℝ) * z^i) * t^(v*n) ≤ (z*t+1)^n := by
  have hs : ⌊v*n⌋₊ ≤ n := Nat.floor_le_of_le
    (mul_le_of_le_one_left (Nat.cast_nonneg n) hv'.le)
  rw [sum_mul, add_pow]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hs))
    (fun _ _ _ => by positivity))
  refine sum_le_sum fun i hi => ?_
  have h : (i : ℝ) ≤ v*n :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))).trans (Nat.floor_le (by positivity))
  have hpow := Real.rpow_le_rpow_of_exponent_ge ht ht' h
  rw [Real.rpow_natCast] at hpow
  refine (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (n.choose i : ℝ) * z^i)).trans ?_
  rw [mul_pow, one_pow, mul_one, mul_assoc, mul_comm (n.choose i : ℝ)]

private lemma weighted_normalization (n : ℕ) (z v : ℝ)
    (hz : 0 < z) (hv : 0 < v) (hv' : v < 1) :
    Real.exp ((n : ℝ) * (Real.binEntropy v + v * Real.log z)) *
      (v / (z*(1-v)))^(v*n) = (z * (v/(z*(1-v))) + 1)^n := by
  have hu := sub_pos.mpr hv'
  have ht : 0 < v/(z*(1-v)) := by positivity
  have hi : z * (v/(z*(1-v))) + 1 = (1-v)⁻¹ := by field_simp; ring
  rw [hi, Real.rpow_def_of_pos ht, ← Real.exp_add, Real.binEntropy, Real.log_div hv.ne'
    (mul_pos hz hu).ne', Real.log_mul hz.ne' hu.ne', Real.log_inv v]
  have he : (n : ℝ) * (v * -Real.log v + (1-v) * Real.log (1-v)⁻¹ + v * Real.log z) +
      (Real.log v - (Real.log z + Real.log (1-v))) * (v*n) =
      n * Real.log (1-v)⁻¹ := by
    rw [Real.log_inv]
    ring
  rw [he, Real.exp_nat_mul, Real.exp_log (inv_pos.mpr hu)]

/-- Count length-`n` strings with at most `⌊v*n⌋₊` marked positions and
`ζ` choices per marked position. Both entropies in the exponent use nats. -/
theorem weighted_binomial_bound (n ζ : ℕ) (v : ℝ) (hz : 0 < ζ)
    (hv : 0 < v) (hmax : v ≤ (ζ : ℝ)/(ζ+1)) :
    (↑(∑ i ∈ range (⌊v * (n:ℝ)⌋₊ + 1), n.choose i * ζ^i) : ℝ) ≤
      Real.exp ((n:ℝ) * (Real.binEntropy v + v * Real.log ζ)) := by
  have hz' : 0 < (ζ:ℝ) := Nat.cast_pos.mpr hz
  have hv' : v < 1 := hmax.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have hu := sub_pos.mpr hv'
  have ht : 0 < v / ((ζ:ℝ)*(1-v)) := by positivity
  have ht' : v / ((ζ:ℝ)*(1-v)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h := (le_div_iff₀ (by positivity)).mp hmax
    linarith
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos ht (v*n))).mp
  rw [weighted_normalization n ζ v hz' hv hv']
  exact weighted_sum _ _ _ _ hz' ht ht' hv hv'

end Noncomputability.Advances
end
end

/- Advances.Decay.PolynomialRate -/
section
/-!
# Entropy after Schmidt truncation

A large overlap at a larger rank gives an entropy upper bound. We work
with the supremum directly, so no choice of a maximizing input is needed.
-/

noncomputable section
namespace Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo Finset
open Filter Topology

theorem minimumEntropy_le_maxMass {I O K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype O] [DecidableEq O] [Nonempty O] [Fintype K] (N : KrausChannel I O K)
    (d : ℕ) (hd : 0 < d) :
    N.minimumEntropy ≤ Real.log d + Real.log 2 +
      (1 - maxMass N d) * Real.log (Fintype.card O) := by
  have h (v : I → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
      (s : Finset O) (hs : s.card ≤ d) :
      N.minimumEntropy ≤ Real.log d + Real.log 2 +
        (1 - ∑ i ∈ s, (N.output (pureState v hv)).weights i) * Real.log (Fintype.card O) := by
    let ρ := N.output (pureState v hv)
    refine ((Channel.le_minimumEntropy_iff_pure N _).mp le_rfl v hv).trans ?_
    simpa only [DensityMatrix.vonNeumann, shannon, neg_mul, sum_neg_distrib] using
      truncation_entropy_upper ρ.weights ρ.weights_nonneg ρ.weights_sum d hd s hs
  have hlog : 0 ≤ Real.log (Fintype.card O) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := O))
  rcases hlog.eq_or_lt with he | hl
  · obtain ⟨j⟩ := ‹Nonempty I›
    simpa [← he] using h _ (basis_unit j) ∅ (by simp)
  · have ha : maxMass N d ≤
        (Real.log d + Real.log 2 + Real.log (Fintype.card O) - N.minimumEntropy) /
          Real.log (Fintype.card O) := by
      refine maxMass_le N d fun v hv s hs => (le_div_iff₀ hl).mpr ?_
      linarith only [h v hv s hs]
    linarith only [(le_div_iff₀ hl).mp ha]

private lemma count_pos (n s ζ : ℕ) :
    0 < ∑ j ∈ range (s+1), n.choose j * ζ ^ j := by
  have h := single_le_sum (f := fun j => n.choose j * ζ ^ j)
    (s := range (s+1)) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.zero_lt_succ s))
  exact lt_of_lt_of_le (by simp) h

/-- The entropy rate bound from a single enlarged rank budget. The last two
terms vanish when the leading mass tends to one. Entropies are in nats. -/
theorem entropy_bound_block (T : Channel) (R v ε : ℝ) (n ζ : ℕ)
    (hR : 0 ≤ R) (hz : 0 < ζ) (hv : 0 < v) (hmax : v ≤ (ζ:ℝ)/(ζ+1))
    (hm : 1 - ε ≤ maxMass (positiveTensorPower T.kraus n)
      (rankBudget R n * ∑ j ∈ range (⌊v * ((n+1 : ℕ) : ℝ)⌋₊+1),
        (n+1).choose j * ζ ^ j)) :
    T.hInf * Real.log 2 ≤ R * Real.log 2 + (Real.binEntropy v + v * Real.log ζ) +
      1 / ((n+1 : ℕ) : ℝ) * Real.log 2 + ε * Real.log T.output := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let _ : NeZero T.output := ⟨T.output_pos.ne'⟩
  let m := (↑(n+1 : ℕ) : ℝ)
  let c := ∑ j ∈ range (⌊v * m⌋₊+1), (n+1).choose j * ζ ^ j
  let N := positiveTensorPower T.kraus n
  have hm' : 1 - maxMass N (rankBudget R n * c) ≤ ε := sub_le_comm.mp hm
  have hc : 0 < c := count_pos _ _ _
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have hb : (0:ℝ) < rankBudget R n := by exact_mod_cast rankBudget_pos R n
  have hm0 : 0 < m := by unfold m; positivity
  have hd : 0 ≤ Real.log T.output := Real.log_nonneg (by exact_mod_cast T.output_pos)
  have hcount : Real.log c ≤ m * (Real.binEntropy v + v * Real.log ζ) := by
    simpa only [Real.log_exp] using
      Real.log_le_log hc' (weighted_binomial_bound (n+1) ζ v hz hv hmax)
  have he := minimumEntropy_le_maxMass N _ (Nat.mul_pos (rankBudget_pos R n) hc)
  rw [Nat.cast_mul, Real.log_mul hb.ne' hc'.ne', positiveTensorIndex_card,
    Fintype.card_fin, Nat.cast_pow, Real.log_pow] at he
  have hbase : T.hInf * m * Real.log 2 ≤ N.minimumEntropy := by
    have hx := T.hInf_le_h n
    rw [Channel.h, le_div_iff₀ hm0, le_div_iff₀ Scalar.log_two_pos] at hx
    exact hx
  apply le_of_mul_le_mul_left _ hm0
  calc
    _ = T.hInf * m * Real.log 2 := by ring
    _ ≤ _ := hbase.trans he
    _ ≤ m * R * Real.log 2 + m * (Real.binEntropy v + v * Real.log ζ) + Real.log 2 +
          ε * (m * Real.log T.output) :=
      add_le_add (add_le_add (add_le_add (rankBudget_log_bounds R hR n).2 hcount) le_rfl)
        (mul_le_mul_of_nonneg_right hm' (mul_nonneg hm0.le hd))
    _ = _ := by
      change _ = m * (_ + 1 / m * Real.log 2 + _)
      field_simp

end Noncomputability.Advances
end
end

/- Advances.Decay.PolynomialLimit -/
section
/-!
# Asymptotic form of the projection estimate

The finite prefactor in the projection error is independent of blocklength.
Dividing by any strictly larger exponential base forces the relative
error to vanish. We then approach the endpoint degree from below.
-/

noncomputable section
namespace Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo Finset Polynomial
open Filter Topology

namespace Decay

/-- The finite comparison proved by applying the filter to a trial vector. -/
def FilterBound (T : Channel) (R : ℝ) (ζ : ℕ) : Prop :=
  ∀ (n s : ℕ) (p : ℝ[X]), p.natDegree ≤ s → ∀ δ : ℝ,
    (∀ i : ℕ, i ≤ n+1 → ((if i = 0 then 1 else 0 : ℝ) - p.eval (i : ℝ)) ^ 2 ≤ δ) →
    ∀ w : ℝ, 0 < w → w < overlap T R n →
    1 - δ / w ≤ maxMass (positiveTensorPower T.kraus n)
      (rankBudget R n * ∑ j ∈ range (s+1), (n+1).choose j * ζ ^ j)

private lemma relative_error_tendsto (a J b : ℝ) (hb : Real.exp (-J) < b) :
    Tendsto (fun n : ℕ => Real.exp (a - ((n+1 : ℕ) : ℝ) * J) / b ^ (n+1))
      atTop (𝓝 0) := by
  have hb' := (Real.exp_pos _).trans hb
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (Real.exp_pos (-J)).le hb'.le) ((div_lt_one hb').mpr hb)
  have ht := ((h.comp (tendsto_add_atTop_nat 1)).const_mul (Real.exp a))
  simp only [Function.comp_def, mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [div_pow, ← Real.exp_nat_mul, ← mul_div_assoc, ← Real.exp_add, mul_neg, ← sub_eq_add_neg]

private lemma max_lt_one (ζ : ℕ) : (ζ : ℝ) / (ζ+1) < 1 :=
  (div_lt_one (by positivity)).mpr (lt_add_one _)

/-- The strict entropy gap absorbs the vanishing error and the rounding term. -/
private theorem eventual_of_gap (T : Channel) (R v b : ℝ) (ζ : ℕ)
    (hf : FilterBound T R ζ) (hR : 0 ≤ R) (hz : 0 < ζ) (hv : 0 < v)
    (hmax : v ≤ (ζ:ℝ)/(ζ+1))
    (hgap : R * Real.log 2 + (Real.binEntropy v + v * Real.log ζ) < T.hInf * Real.log 2)
    (hb : Real.exp (-(∫ x in (0:ℝ)..v, Real.log ((1+x)/(1-x)))) < b) :
    ∀ᶠ n in atTop, overlap T R n ≤ b ^ (n+1) := by
  let a := Real.log ((1+v)/(1-v))
  let J := ∫ x in (0:ℝ)..v, Real.log ((1+x)/(1-x))
  have hb' := (Real.exp_pos _).trans hb
  let g := R * Real.log 2 + (Real.binEntropy v + v * Real.log ζ)
  have ht := ((tendsto_const_nhds (x := g)).add
    (one_div_block_tendsto.mul_const (Real.log 2))).add
      ((relative_error_tendsto a J b hb).mul_const (Real.log T.output))
  simp only [zero_mul, add_zero] at ht
  filter_upwards [ht.eventually_lt_const hgap] with n hn
  by_contra! hw
  obtain ⟨p, hp, hδ⟩ := discrete_projection_integral (n+1) v (Nat.succ_pos _) hv.le
    (hmax.trans_lt (max_lt_one ζ))
  have hm := hf n _ p hp _ (fun i hi =>
    le_trans (single_le_sum (f := fun j : ℕ =>
      ((if j = 0 then 1 else 0 : ℝ) - p.eval (j : ℝ))^2)
        (fun _ _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hi))) hδ)
    _ (pow_pos hb' _) hw
  exact hn.not_ge (entropy_bound_block T R v _ n ζ hR hz hv hmax hm)

private lemma cost_strictMono (ζ : ℕ) (hz : 0 < ζ) :
    StrictMonoOn (fun v : ℝ => Real.binEntropy v + v * Real.log ζ) (Set.Icc 0 (ζ/(ζ+1:ℝ))) := by
  have h := Real.qaryEntropy_strictMonoOn (q := ζ+1) (by omega)
  rw [show 1 - 1 / (↑(ζ+1 : ℕ) : ℝ) = (ζ:ℝ)/(ζ+1) by
    push_cast
    field_simp
    ring] at h
  intro x hx y hy hxy
  simpa [Real.qaryEntropy, add_comm] using h hx hy hxy

private lemma exponent_left (v : ℝ) (hv : 0 < v) (hv' : v < 1) :
    ContinuousWithinAt (fun u : ℝ =>
      Real.exp (-(∫ x in (0:ℝ)..u, Real.log ((1+x)/(1-x))))) (Set.Iio v) v := by
  have hc : ContinuousOn (fun x : ℝ => Real.log ((1+x)/(1-x))) (Set.uIcc 0 v) := by
    rw [Set.uIcc_of_le hv.le]
    have hp (x : ℝ) (hx : x ∈ Set.Icc 0 v) : 0 < 1-x := sub_pos.mpr (hx.2.trans_lt hv')
    refine ((continuousOn_const.add (continuousOn_id' _)).div
      (continuousOn_const.sub (continuousOn_id' _)) (fun x hx => (hp x hx).ne')).log ?_
    intro x hx
    exact (div_pos (add_pos_of_pos_of_nonneg zero_lt_one hx.1) (hp x hx)).ne'
  have hi := intervalIntegral.continuousOn_primitive_interval
    (hc.integrableOn_uIcc (μ := MeasureTheory.volume))
  rw [Set.uIcc_of_le hv.le] at hi
  have ht := (hi v ⟨hv.le, le_rfl⟩).mono_of_mem_nhdsWithin
    (mem_of_superset (Ioo_mem_nhdsLT hv) Set.Ioo_subset_Icc_self)
  exact ht.neg.rexp

/-- The rank cost may equal the entropy budget at the target degree. -/
theorem eventual_of_filter (T : Channel) (R v b : ℝ) (ζ : ℕ)
    (hf : FilterBound T R ζ) (hR : 0 ≤ R) (hz : 0 < ζ) (hv : 0 < v)
    (hmax : v ≤ (ζ:ℝ)/(ζ+1))
    (hgap : R * Real.log 2 + (Real.binEntropy v + v * Real.log ζ) ≤ T.hInf * Real.log 2)
    (hb : Real.exp (-(∫ x in (0:ℝ)..v, Real.log ((1+x)/(1-x)))) < b) :
    ∀ᶠ n in atTop, overlap T R n ≤ b ^ (n+1) := by
  have ht := exponent_left v hv (hmax.trans_lt (max_lt_one ζ))
  obtain ⟨u, hu, hub⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hv)).and
    (ht.tendsto.eventually_lt_const hb)).exists
  have hu' := hu.2.le.trans hmax
  have hh := cost_strictMono ζ hz ⟨hu.1.le, hu'⟩ ⟨hv.le, hmax⟩ hu.2
  exact eventual_of_gap T R u b ζ hf hR hz hu.1 hu'
    ((add_lt_add_right hh _).trans_le hgap) hub

theorem eventual_exists (T : Channel) (R : ℝ) (ζ : ℕ)
    (hf : FilterBound T R ζ) (hz : 0 < ζ) (hR : 0 ≤ R) (hlt : R < T.hInf) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ᶠ n in atTop, overlap T R n ≤ b ^ (n+1) := by
  have hc : Continuous (fun v : ℝ =>
      R * Real.log 2 + (Real.binEntropy v + v * Real.log ζ)) :=
    continuous_const.add (Real.binEntropy_continuous.add (continuous_id'.mul continuous_const))
  have h0 : R * Real.log 2 + (Real.binEntropy 0 + 0 * Real.log ζ) < T.hInf * Real.log 2 := by
    simpa using mul_lt_mul_of_pos_right hlt Scalar.log_two_pos
  have hv0 : 0 < (ζ : ℝ)/(ζ+1) := by positivity
  obtain ⟨v, hv, hgap⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hv0)).and
    (hc.continuousWithinAt.tendsto.eventually_lt_const h0)).exists
  have hj := decay_integral_lower v hv.1.le (hv.2.trans (max_lt_one ζ))
  have hlt' := Real.exp_lt_one_iff.mpr (neg_neg_of_pos
    ((sq_pos_of_pos hv.1).trans_le hj))
  obtain ⟨b, hb, hb'⟩ := exists_between hlt'
  exact ⟨b, (Real.exp_pos _).trans hb, hb',
    eventual_of_gap T R v b ζ hf hR hz hv.1 hv.2.le hgap hb⟩

end Decay
end Noncomputability.Advances
end
end

/- Advances.Decay.SchmidtPattern -/
section
/-!
# Rank growth under polynomial filtering

For the sites in `S`, fix a row and column index on the `E` factor.
Each such choice leaves a product of two local maps on the grouped
factors and hence increases no Schmidt rank. Summing over the choices
costs at most `(dim E)^(2 * S.card)`.
-/

noncomputable section
namespace Noncomputability.Advances

open Finset Polynomial
variable {E B : Type} [DecidableEq E] [DecidableEq B] {n : ℕ}

namespace Schmidt

private def leftMap (S : Finset (Fin n)) (a : S → E × E) :
    Matrix (Fin n → E) (Fin n → E) ℂ :=
  Matrix.of fun x z => if a = (fun i : S => (x i, z i)) then
    ∏ i, if i ∈ S then 1 else (1 : Matrix E E ℂ) (x i) (z i)
    else 0

private def rightMap (D : Matrix (E × B) (E × B) ℂ) (S : Finset (Fin n)) (a : S → E × E) :
    Matrix (Fin n → B) (Fin n → B) ℂ :=
  Matrix.of fun v w => ∏ i, if h : i ∈ S then
    D ((a ⟨i,h⟩).1, w i) ((a ⟨i,h⟩).2, v i)
    else (1 : Matrix B B ℂ) (w i) (v i)

private lemma product_decomp [Fintype E] (D : Matrix (E × B) (E × B) ℂ) (S : Finset (Fin n))
    (x : Fin n → E) (w : Fin n → B) (z : Fin n → E) (v : Fin n → B) :
    pattern D S (x,w) (z,v) =
      ∑ a : S → E × E, leftMap S a x z * rightMap D S a v w := by
  simp only [leftMap, Matrix.of_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  rw [rightMap, Matrix.of_apply, ← prod_mul_distrib]
  unfold pattern wordMatrix
  rw [Matrix.of_apply]
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ S
  · simp [h]
  · by_cases hx : x i = z i <;> simp [h, Matrix.one_apply, hx]

lemma subset_count (n s d : ℕ) :
    (∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ s), d ^ S.card) =
    ∑ j ∈ range (s+1), n.choose j * d ^ j := by
  have h := sum_fiberwise_eq_sum_filter (univ : Finset (Finset (Fin n))) (range (s+1))
    Finset.card (fun S => d ^ S.card)
  simp only [mem_range, Nat.lt_succ_iff] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  have hset : (univ : Finset (Finset (Fin n))).filter (fun S => S.card = j) =
      powersetCard j univ := by
    ext
    simp [mem_powersetCard]
  rw [hset, sum_powersetCard j univ (fun r => d ^ r), card_univ, Fintype.card_fin,
    smul_eq_mul]

end Schmidt

variable [Fintype E] [Fintype B]

/-- The rank cost of a product acting nontrivially on `S` is at most
the number of ways to assign two `E` indices to each site of `S`. -/
theorem pattern_rank (D : Matrix (E × B) (E × B) ℂ) (y : PairWords E B n → ℂ)
    (S : Finset (Fin n)) :
    (reshape ((pattern D S).mulVec y)).rank ≤
      (reshape y).rank * (Fintype.card E ^ 2) ^ S.card := by
  have h := Schmidt.rank_mulVec (pattern D S) _ _ (Schmidt.product_decomp D S) y
  simpa only [Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, sq] using h

/-- Arbitrary coefficients are allowed, including zero. -/
theorem pattern_sum_rank (D : Matrix (E × B) (E × B) ℂ) (y : PairWords E B n → ℂ)
    (s : ℕ) (c : Finset (Fin n) → ℂ) :
    (reshape ((∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ s),
      c S • pattern D S).mulVec y)).rank ≤
        (reshape y).rank * ∑ j ∈ range (s+1), n.choose j * (Fintype.card E ^ 2) ^ j := by
  rw [Matrix.sum_mulVec, Schmidt.reshape_sum, ← Schmidt.subset_count, mul_sum]
  refine (Schmidt.rank_sum _ _).trans (sum_le_sum fun S _ => ?_)
  rw [Matrix.smul_mulVec, Schmidt.reshape_smul]
  exact (Schmidt.rank_smul _ _).trans (pattern_rank D y S)

/-- The polynomial degree controls the rank of every filtered trial vector. -/
theorem wordFilter_rank {s : ℕ} (P : Matrix (E × B) (E × B) ℂ) (p : ℝ[X])
    (hp : p.natDegree ≤ s) (y : PairWords E B n → ℂ) :
    (reshape ((wordFilter P p).mulVec y)).rank ≤
      (reshape y).rank * ∑ j ∈ range (s+1), n.choose j * (Fintype.card E ^ 2) ^ j := by
  obtain ⟨c, hc⟩ := wordFilter_expansion (n := n) P p hp
  rw [hc]
  exact pattern_sum_rank (1-P) y s c

end Noncomputability.Advances
end
end

/- Advances.Decay.IsometryFilter -/
section
/-! Transferring a polynomial projection estimate to leading Schmidt mass. -/

namespace Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo Finset Polynomial
open scoped Matrix

theorem filter_mass_of_rank (T : Channel) (R : ℝ) (n d : ℕ) (p : ℝ[X])
    (hr : ∀ y : PairWords (Fin T.output) (Fin T.env) (n+1) → ℂ,
      (reshape (wordFilter (rangeProj T) p *ᵥ y)).rank ≤ (reshape y).rank * d)
    (δ : ℝ) (hδ : ∀ i : ℕ, i ≤ n+1 → ((if i = 0 then 1 else 0 : ℝ) - p.eval (i : ℝ)) ^ 2 ≤ δ)
    (w : ℝ) (hw : 0 < w) (hw' : w < overlap T R n) :
    1 - δ / w ≤ maxMass (positiveTensorPower T.kraus n) (rankBudget R n * d) := by
  have hn := mt (overlap_le_iff T R n w hw.le).mpr hw'.not_ge
  push Not at hn
  obtain ⟨y, hy, hrank, ha⟩ := hn
  have he := wordFilter_error (rangeProj T) (rangeProj_hermitian T) (rangeProj_idem T)
    p δ hδ y
  simp only [← Complex.normSq_eq_norm_sq, hy, mul_one] at he
  obtain ⟨v,hv,s,hs,hm⟩ := projected_mass T n y _ _ δ rfl (hw.trans ha) he
  have hcard : s.card ≤ rankBudget R n * d :=
    hs.trans ((hr y).trans (Nat.mul_le_mul_right _ hrank))
  have hmax := mass_le_maxMass (positiveTensorPower T.kraus n) _ v hv s hcard
  rw [sub_le_comm, le_div_iff₀ hw]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hmax 1) hw.le).trans
    ((mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr (mass_le_one _ _))).trans hm)

/-- For every strict lower bound on the trial overlap, the filtered vector
gives a lower bound on mass at the larger rank. No maximizer is required. -/
theorem filter_mass (T : Channel) (R : ℝ) (n s : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ s)
    (δ : ℝ) (hδ : ∀ i : ℕ, i ≤ n+1 → ((if i = 0 then 1 else 0 : ℝ) - p.eval (i : ℝ)) ^ 2 ≤ δ)
    (w : ℝ) (hw : 0 < w) (hw' : w < overlap T R n) :
    1 - δ / w ≤ maxMass (positiveTensorPower T.kraus n)
      (rankBudget R n * ∑ j ∈ range (s+1), (n+1).choose j * (T.output ^ 2) ^ j) := by
  refine filter_mass_of_rank T R n _ p (fun y => ?_) δ hδ w hw hw'
  simpa only [Fintype.card_fin] using wordFilter_rank (rangeProj T) p hp y

end Noncomputability.Advances
end

/- Advances.Decay.EntropyRate -/
section
/-! # Rates below the regularized minimum output entropy have exponential decay -/

noncomputable section
namespace Noncomputability.Advances
open Nonadditivity Filter Topology

/-- Any base above the integral exponent works eventually. This version only
uses the elementary matrix-unit expansion on the output side. -/
theorem eventual_decay_quantitative (T : Channel) (R v b : ℝ)
    (hR : 0 ≤ R) (hv : 0 < v)
    (hmax : v ≤ ((T.output ^ 2 : ℕ) : ℝ) / ((T.output ^ 2 : ℕ) + 1 : ℝ))
    (hgap : R * Real.log 2 + (Real.binEntropy v + v * Real.log (T.output ^ 2 : ℕ)) ≤
      T.hInf * Real.log 2)
    (hb : Real.exp (-(∫ x in (0:ℝ)..v, Real.log ((1+x)/(1-x)))) < b) :
    ∀ᶠ n in atTop, overlap T R n ≤ b ^ (n+1) :=
  Decay.eventual_of_filter T R v b (T.output ^ 2) (filter_mass T R)
    hR (pow_pos T.output_pos _) hv hmax hgap hb

/-- Strictly below the regularized minimum output entropy, a fixed exponential
base less than one bounds all sufficiently large blocks. -/
theorem eventual_decay (T : Channel) (R : ℝ) (hR : 0 ≤ R) (hlt : R < T.hInf) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ᶠ n in atTop, overlap T R n ≤ b ^ (n+1) :=
  Decay.eventual_exists T R (T.output ^ 2) (filter_mass T R)
    (pow_pos T.output_pos _) hR hlt

end Noncomputability.Advances
end
end


