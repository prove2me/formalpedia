-- Prove2me | Definitions.hex_ad.hex_2b.Def_NCEntropy32
-- name    : NCEntropy32
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:10:46.065484+00:00
-- url     : https://prove2.me/theorems/ad2b5ee3-18f0-56ab-a576-5f966671d822
-- title:
--   Hash collisions, conditional probabilities and prediction
-- statement:
--   For a binary word of $b$ bits, the collision probability of a random full-rank hash bounds the average logarithmic loss in predicting a symbol given the sampled data. The resulting estimates distinguish predictable positions from those with nearly $b$ bits of uncertainty. Tests on partitions of two samples control the sizes and overlaps of the sets of predictable positions.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.FlipEntropy, Noncomputability.ExcessAverage, Noncomputability.HashLog, Noncomputability.HashCollision.

import Definitions.hex_74.hex_0f.Def_NCEntropy31
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/- Noncomputability.FlipEntropy -/
section
/-! # Flipping one coordinate of a uniform mask

Adding a missing coordinate is the inverse of deleting a present one.
After this change of variables, each conditional entropy is at most
its contribution in a chain rule for the retained tuple.
-/

namespace Noncomputability.Sampling
open Control Survival Finset
open scoped symmDiff

variable {Ω : Type} [Fintype Ω] {b n : ℕ} {W : Type} [Fintype W] [DecidableEq W]

private theorem flip_sum (h : Fin n → Masks n → ℝ) :
    (∑ A : Masks n, ∑ i ∈ Aᶜ, h i A) = ∑ A : Masks n, ∑ i ∈ A, h i (A.erase i) := by
  have expand (A : Masks n) (v : Fin n → ℝ) :
      (∑ i ∈ A, v i) = ∑ i, if i ∈ A then v i else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  calc
    _ = ∑ A : Masks n, ∑ i, if i ∈ Aᶜ then h i A else 0 :=
      sum_congr rfl fun A _ => expand _ _
    _ = ∑ A : Masks n, ∑ i, if i ∈ A then h i (A.erase i) else 0 := by
      conv_lhs => rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      let e : Equiv.Perm (Masks n) :=
        ⟨(· ∆ {i}), (· ∆ {i}), symmDiff_left_involutive _, symmDiff_left_involutive _⟩
      refine sum_equiv e (by simp) ?_
      intro A _
      have app (X) : e X = X ∆ {i} := rfl
      by_cases hi : i ∈ A
      · simp [app, mem_symmDiff, hi]
      · have erase : (e A).erase i = A := by
          ext j
          by_cases hj : j = i
          · subst j
            simp [hi]
          · simp [app, mem_symmDiff, hj]
        have hit : i ∈ e A := by simp [app, mem_symmDiff, hi]
        rw [erase, if_pos hit, if_pos (mem_compl.mpr hi)]
    _ = _ := sum_congr rfl fun A _ => (expand A _).symm

variable (q : Ω → ℝ) (pos : ∀ z, 0 ≤ q z) (one : ∑ z, q z = 1)
    (X : Ω → Rows b n) (Z : Ω → W)

include pos one

private theorem insert_bound (A : Masks n) (i : Fin n) :
    given q (fun z => X z i) (fun z => (retain (X z) A,Z z)) +
      given q (fun z => retain (X z) A) Z ≤
      given q (fun z => retain (X z) (insert i A)) Z := by
  let L := fun z => retain (X z) A
  let R := fun z => retain (X z) (insert i A)
  have pair := determined_bits q pos one (fun z => ((L z,Z z),X z i))
    (fun z => (Z z,R z)) (by
      intro u v h
      obtain ⟨hz,hr⟩ := Prod.mk.inj h
      have sub : A ⊆ insert i A := subset_insert _ _
      exact Prod.ext (Prod.ext (retain_subset_eq _ _ _ _ _ sub sub hr) hz)
        (by simpa [R, retain] using congrFun hr i))
  have swap := determined_bits q pos one (fun z => (Z z,L z)) (fun z => (L z,Z z))
    (fun _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  unfold given
  linarith only [pair, swap]

private theorem deletion_bound (A : Masks n) :
    (∑ i ∈ A, given q (fun z => X z i) (fun z => (retain (X z) (A.erase i),Z z))) ≤
      given q (fun z => retain (X z) A) Z := by
  induction A using Finset.induction_on with
  | empty =>
    rw [sum_empty, given, sub_nonneg]
    exact determined_bits q pos one _ _ (fun _ _ e => (Prod.mk.inj e).1)
  | @insert j A hj ih =>
    rw [sum_insert hj, erase_insert hj]
    refine le_trans (add_le_add le_rfl (le_trans ?_ ih)) (insert_bound q pos one X Z A j)
    refine sum_le_sum fun i _ => ?_
    apply given_le q pos one
    · intro u v h
      have sub := erase_subset_erase i (subset_insert j A)
      exact Prod.ext (retain_subset_eq _ _ _ _ _ sub sub (Prod.mk.inj h).1) (Prod.mk.inj h).2
    · exact fun _ _ _ e => e

/-- The total prediction cost of missing coordinates is bounded by
the total conditional entropy of the observed tuples. -/
theorem flip_entropy :
    (∑ A : Masks n, ∑ i ∈ Aᶜ,
      given q (fun z => X z i) (fun z => (retain (X z) A,Z z))) ≤
    ∑ A : Masks n, given q (fun z => retain (X z) A) Z := by
  rw [flip_sum (fun i A => given q (fun z => X z i) (fun z => (retain (X z) A,Z z)))]
  exact sum_le_sum fun A _ => deletion_bound q pos one X Z A

end Noncomputability.Sampling
end

/- Noncomputability.ExcessAverage -/
section
/-! # Total hash excess for a fixed sample of the second array -/

namespace Noncomputability.Sampling
open Finset
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Averaging the unrevealed single-symbol costs gives at most one
copy of the mean revealed entropy. A hash of the whole array bounds
the latter, leaving twice the whole-array hash excess. -/
theorem excess_average {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (even : 2 ∣ b) (C : Masks n) :
    let Z := fun z : Arrays b n => retain z.2 C
    (∑ A, hashExcess q A C) ≤ Fintype.card (Masks n) *
      (2 * arrayMean q Prod.fst Z - given q Prod.fst Z) := by
  intro Z
  have h := sum_le_sum (s := univ) fun A _ => excess_mask q pos one even A C
  have flip := flip_entropy q pos one Prod.fst Z
  have upper := reveal_le_hash q pos one even Prod.fst Z
  unfold revealMean at upper
  rw [div_le_iff₀ (by positivity)] at upper
  dsimp only at h
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul] at h
  unfold Z at *
  linarith only [h,flip,upper]

end Noncomputability.Sampling
end

/- Noncomputability.HashLog -/
section
/-! # Scalar log-loss estimates for the hash test -/

namespace Noncomputability.Sampling
open Finset

private theorem log_pow_two (k : ℕ) : QIT.log2 ((2 : ℝ)^k) = k := by
  rw [QIT.log2, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

/-- The tangent at an upper bound on the average mass controls the
average negative logarithm, even if some individual masses are larger. -/
private theorem mean_neg_log {H : Type} [Fintype H] [Nonempty H]
    (m : H → ℝ) (pos : ∀ h, 0 < m h) (d : ℝ) (hd : 0 < d)
    (avg : (∑ h, m h) ≤ (Fintype.card H : ℝ) * d) :
    -QIT.log2 d ≤ (∑ h, -QIT.log2 (m h)) / (Fintype.card H : ℝ) := by
  have step (h) : -QIT.log2 d ≤ -QIT.log2 (m h) + (m h / d - 1) / Real.log 2 := by
    have a := Real.log_le_sub_one_of_pos (div_pos (pos h) hd)
    rw [Real.log_div (pos h).ne' hd.ne'] at a
    unfold QIT.log2
    rw [← neg_div, ← neg_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [a]) (Real.log_pos one_lt_two).le
  have total := sum_le_sum (s := univ) fun h _ => step h
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib, ← sum_div, sum_sub_distrib,
    ← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_one] at total
  rw [le_div_iff₀ (by positivity : 0 < (Fintype.card H : ℝ)), mul_comm]
  exact total.trans (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((div_le_iff₀ hd).mpr avg)) (Real.log_pos one_lt_two).le))

/-- A random bin whose mean mass is at most the atom plus the
uniform mass loses at most one bit relative to the truncated loss. -/
theorem mean_bin_log {H : Type} [Fintype H] [Nonempty H] (r : ℝ) (hr : 0 < r)
    (k : ℕ) (m : H → ℝ) (pos : ∀ h, 0 < m h)
    (avg : (∑ h, m h) ≤ (Fintype.card H : ℝ) * (r + 1/(2:ℝ)^k)) :
    min (-QIT.log2 r) (k : ℝ) - 1 ≤ (∑ h, -QIT.log2 (m h)) / (Fintype.card H : ℝ) := by
  let a := max r (1 / (2 : ℝ)^k)
  have ha : 0 < a := hr.trans_le (le_max_left _ _)
  have cap : min (-QIT.log2 r) (k : ℝ) ≤ -QIT.log2 a := by
    unfold a
    rcases max_choice r (1 / (2 : ℝ)^k) with h | h
    · rw [h]
      exact min_le_left _ _
    · rw [h, QIT.log2_one_div, neg_neg, log_pow_two]
      exact min_le_right _ _
  have size : r + 1 / (2 : ℝ)^k ≤ 2 * a := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine le_trans ?_ (mean_neg_log m pos (2*a) (by positivity)
    (avg.trans (mul_le_mul_of_nonneg_left size (Nat.cast_nonneg _))))
  rw [QIT.log2_mul (by norm_num) ha.ne', QIT.log2_two]
  linarith only [cap]

/-- Summing the excess loss over at most 2^b atoms costs at most two bits. -/
theorem loss_tail (r : ℝ) (hr : 0 < r) (b : ℕ) :
    r * max (-QIT.log2 r - (b : ℝ)) 0 ≤ 2/(2 : ℝ)^b := by
  rw [mul_max_of_nonneg _ _ hr.le, mul_zero, max_le_iff]
  refine ⟨?_, by positivity⟩
  have ln : 1 ≤ 2 * Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1/2)
    rw [one_div, Real.log_inv] at h
    linarith only [h]
  have eq : -QIT.log2 r - (b : ℝ) = QIT.log2 ((1 / (2 : ℝ)^b) / r) := by
    rw [div_eq_mul_one_div _ r, QIT.log2_mul (by positivity) (by positivity),
      QIT.log2_one_div, QIT.log2_one_div, log_pow_two]
    ring
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 / (2 : ℝ)^b) / r)
  replace h := mul_le_mul_of_nonneg_left h hr.le
  rw [mul_sub, mul_div_cancel₀ _ hr.ne', mul_one] at h
  rw [eq, QIT.log2, ← mul_div_assoc, div_le_iff₀ (Real.log_pos one_lt_two),
    div_mul_eq_mul_div]
  exact h.trans ((sub_le_self _ hr.le).trans (div_le_div_of_nonneg_right ln (by positivity)))

end Noncomputability.Sampling
end

/- Noncomputability.HashCollision -/
section
/-! # Collision probability of uniform full-rank binary hashes -/

noncomputable section
namespace Noncomputability.Switching
open Sharing Finset

variable {b : ℕ}

/-- Invertible changes of input coordinates permute the surjective maps. -/
private def precompose (e : Word b ≃ₗ[ZMod 2] Word b) : Equiv.Perm (Hash b) where
  toFun h := ⟨h.val.comp e.toLinearMap, h.property.comp e.surjective⟩
  invFun h := ⟨h.val.comp e.symm.toLinearMap, h.property.comp e.symm.surjective⟩
  left_inv h := Subtype.ext (LinearMap.ext fun x => congrArg h.val (e.apply_symm_apply x))
  right_inv h := Subtype.ext (LinearMap.ext fun x => congrArg h.val (e.symm_apply_apply x))

private def kernelCount (x : Word b) : ℝ :=
  ∑ h : Hash b, if h.map x = 0 then (1 : ℝ) else 0

/-- The count is constant away from zero and can only increase at zero. -/
private theorem kernel_min {x : Word b} (hx : x ≠ 0) (y : Word b) :
    kernelCount x ≤ kernelCount y := by
  by_cases hy : y = 0
  · subst y
    refine sum_le_sum fun h _ => ?_
    rw [map_zero, if_pos rfl]
    split <;> simp
  let X := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ x hx
  let Y := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ y hy
  obtain ⟨e,he⟩ := Submodule.exists_linearEquiv_restrict_eq (X.symm.trans Y)
  have eq : e x = y := by
    have h := (he (X 1)).symm
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h
    simpa [X,Y] using h
  rw [← eq]
  exact le_of_eq (Equiv.sum_comp (precompose e)
    (fun h : Hash b => if h.map x = 0 then (1 : ℝ) else 0)).symm

/-- By surjectivity every output has as many preimages as zero. -/
private theorem kernel_size (h : Hash b) :
    (∑ x, if h.map x = 0 then (1 : ℝ) else 0) =
      (Fintype.card (Word b) : ℝ) / (2 : ℝ)^(b/2) := by
  have card : (Fintype.card (Word (b/2)) : ℝ) = (2 : ℝ)^(b/2) := by
    simp [Word, ZMod.card]
  apply (eq_div_iff (by positivity)).mpr
  rw [← card, mul_comm]
  calc
    _ = ∑ _ : Word (b/2), ∑ x, if h.map x = 0 then (1 : ℝ) else 0 := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ y : Word (b/2), ∑ x, if h.map x = y then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun y _ => ?_
      rw [sum_boole, sum_boole, Control.surjective_fibers h.map h.map_onto 0 y]
    _ = _ := by rw [sum_comm]; simp

/-- For distinct words the fraction of hashes giving the same output is
at most the reciprocal of the size of the output alphabet. -/
theorem hash_collision (x y : Word b) (ne : x ≠ y) :
    (∑ h : Hash b, if h.map x = h.map y then (1 : ℝ) else 0) ≤
      (Fintype.card (Hash b) : ℝ) / (2 : ℝ)^(b/2) := by
  have avg := sum_le_sum (s := univ) fun z _ => kernel_min (sub_ne_zero.mpr ne) z
  rw [sum_const, card_univ, nsmul_eq_mul] at avg
  have total : (∑ z : Word b, kernelCount z) = (Fintype.card (Word b) : ℝ) *
      ((Fintype.card (Hash b) : ℝ) / (2 : ℝ)^(b/2)) := by
    unfold kernelCount
    rw [sum_comm]
    simp only [kernel_size, sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_div_assoc, ← mul_div_assoc, mul_comm]
  rw [total] at avg
  have h := (mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card (Word b) : ℝ))).mp avg
  simpa only [kernelCount, map_sub, sub_eq_zero] using h

end Noncomputability.Switching
end
end

/- Noncomputability.ConditionalMass -/
section
/-! # Finite conditional distributions, including null rows -/

namespace Noncomputability.Sampling
open Control Finset

variable {Ω I W : Type} [Fintype Ω] [DecidableEq I] [DecidableEq W]
  (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u)

include pos

private theorem mass_nonneg {A : Type} [DecidableEq A] (V : Ω → A) (a : A) :
    0 ≤ law w V a := sum_nonneg fun u _ => by split <;> [exact pos u; exact le_rfl]

private theorem mass_pos {A : Type} [DecidableEq A] (V : Ω → A) (u : Ω) (p : 0 < w u) :
    0 < law w V (V u) := by
  apply p.trans_le
  have nn (v : Ω) (_ : v ∈ univ) : 0 ≤ (if V v = V u then w v else 0) := by
    split <;> [exact pos v; exact le_rfl]
  simpa only [if_true] using! single_le_sum nn (mem_univ u)

variable (X : Ω → I) (Z : Ω → W)

theorem conditional_nonneg (z : W) (x : I) : 0 ≤ conditionalMass w X Z z x :=
  div_nonneg (mass_nonneg w pos (fun u => (Z u,X u)) _) (mass_nonneg w pos Z _)

theorem conditional_pos (u : Ω) (p : 0 < w u) :
    0 < conditionalMass w X Z (Z u) (X u) :=
  div_pos (mass_pos w pos (fun v => (Z v,X v)) u p) (mass_pos w pos Z u p)

theorem conditional_sum [Fintype I] (z : W) : ∑ x, conditionalMass w X Z z x ≤ 1 := by
  have marginal : ∑ x, law w (fun u => (Z u,X u)) (z,x) = law w Z z := by
    unfold law
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    by_cases h : Z u = z <;> simp [h]
  unfold conditionalMass
  rw [← sum_div, marginal]
  rcases (mass_nonneg w pos Z z).eq_or_lt with hz | hz
  · simp [← hz]
  · exact (div_self hz.ne').le

end Noncomputability.Sampling
end

/- Noncomputability.BinMass -/
section
/-! # Expected conditional mass of a hash bin -/

namespace Noncomputability.Sampling
open Control Switching Sharing Finset

variable {Ω W : Type} [Fintype Ω] [DecidableEq W] {b : ℕ}

/-- Sum the conditional weights in the fiber of a deterministic map.
The same identity holds if the conditioning event has weight zero. -/
private theorem conditional_map {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    (w : Ω → ℝ) (X : Ω → I) (Z : Ω → W) (f : I → J) (z : W) (y : J) :
    conditionalMass w (fun v => f (X v)) Z z y =
      ∑ x, conditionalMass w X Z z x * (if f x = y then (1 : ℝ) else 0) := by
  simp only [conditionalMass, div_mul_eq_mul_div, ← sum_div]
  refine congrArg (fun a => a / law w Z z) ?_
  simp only [law, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_eq_single (X v)]
  · by_cases h : Z v = z <;> simp [h]
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

/-- The target word is always in its bin. Each other word contributes
at most the reciprocal of the output alphabet size in expectation. -/
theorem bin_mass (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u) (X : Ω → Word b) (Z : Ω → W) (u : Ω) :
    (∑ h : Hash b, conditionalMass w (fun v => h.map (X v)) Z (Z u) (h.map (X u))) ≤
      (Fintype.card (Hash b) : ℝ) * (conditionalMass w X Z (Z u) (X u) + 1/(2:ℝ)^(b/2)) := by
  let p := conditionalMass w X Z (Z u)
  let N := (Fintype.card (Hash b) : ℝ)
  let ε := 1/(2:ℝ)^(b/2)
  have n0 : 0 ≤ N := Nat.cast_nonneg _
  have e0 : 0 ≤ ε := by unfold ε; positivity
  have coll (x : Word b) : (∑ h : Hash b, if h.map x = h.map (X u) then (1:ℝ) else 0) ≤
      N * ((if x = X u then 1 else 0) + ε) := by
    by_cases hx : x = X u
    · subst x
      simp only [if_true, sum_const, card_univ, nsmul_eq_mul, mul_one]
      exact le_mul_of_one_le_right n0 (le_add_of_nonneg_right e0)
    · rw [if_neg hx, zero_add]
      simpa only [N, ε, ← mul_div_assoc, mul_one] using hash_collision x (X u) hx
  simp_rw [conditional_map w X Z]
  rw [sum_comm]
  calc
    _ ≤ ∑ x, N * ((if x = X u then p x else 0) + p x * ε) := by
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (coll x) (conditional_nonneg w pos X Z (Z u) x)).trans_eq ?_
      change p x * _ = _
      by_cases hx : x = X u <;> simp only [hx, if_true, if_false] <;> ring
    _ = N * (p (X u) + (∑ x, p x) * ε) := by
      rw [← mul_sum, sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), ← sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_of_le_one_left e0 (conditional_sum w pos X Z (Z u)))) n0

end Noncomputability.Sampling
end

/- Noncomputability.GivenPointLoss -/
section
/-! # Conditional entropy as expected pointwise logarithmic loss -/

namespace Noncomputability.Sampling
open Control Finset

variable {Ω I W : Type} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

private theorem observed_log (w : Ω → ℝ) (X : Ω → I) :
    bits (law w X) = -(∑ u, w u * QIT.log2 (law w X (X u))) := by
  have term (p : ℝ) : QIT.xlog2 p = p * QIT.log2 p := by
    by_cases h : p = 0 <;> simp [QIT.xlog2,h]
  have push (h : I → ℝ) : ∑ x, law w X x * h x = ∑ u, w u * h (X u) := by
    simp only [law, sum_mul]
    rw [sum_comm]
    simp
  simp only [bits, term]
  rw [push (fun x => QIT.log2 (law w X x))]

omit [Fintype I] in
private theorem reported_positive (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u)
    (X : Ω → I) (u : Ω) (hu : w u ≠ 0) : 0 < law w X (X u) := by
  refine lt_of_lt_of_le (lt_of_le_of_ne (pos u) (Ne.symm hu)) ?_
  have term (v : Ω) (_ : v ∈ univ) : 0 ≤ (if X v = X u then w v else 0) :=
    ite_nonneg (pos v) le_rfl
  simpa only [law, if_true] using single_le_sum term (mem_univ u)

/-- Only samples of positive mass require a logarithm of a ratio. For
each such sample the joint and conditioning atoms both have positive mass.
The identity also holds before normalizing the weights. -/
theorem given_point_loss (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u) (_one : ∑ u, w u = 1)
    (X : Ω → I) (Z : Ω → W) :
    given w X Z = ∑ u, w u * pointLoss w X Z u := by
  rw [given, observed_log, observed_log, ← sum_neg_distrib, ← sum_neg_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : w u = 0
  · simp [hu]
  have joint := reported_positive w pos (fun a => (Z a,X a)) u hu
  have side := reported_positive w pos Z u hu
  simp only [pointLoss, conditionalMass, QIT.log2, Real.log_div joint.ne' side.ne']
  ring

end Noncomputability.Sampling
end

/- Noncomputability.HashTruncation -/
section
/-! # Uniform hashing controls the truncated conditional log loss -/

namespace Noncomputability.Sampling
open Sharing Switching Finset

/-- Average the log loss of the bin containing each sampled word.
A zero-weight sample contributes nothing on both sides. -/
theorem hash_truncation {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W] {b : ℕ}
    (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u) (one : ∑ u, w u = 1)
    (X : Ω → Word b) (Z : Ω → W) :
    (∑ u, w u * min (pointLoss w X Z u) ((b/2 : ℕ) : ℝ)) ≤ hashMean w X Z + 1 := by
  letI : Nonempty (Hash b) := hash_nonempty b
  have step (u : Ω) :
      w u * (min (pointLoss w X Z u) ((b/2 : ℕ) : ℝ) - 1) ≤
        w u * ((∑ h : Hash b, pointLoss w (fun v => h.map (X v)) Z u) /
          (Fintype.card (Hash b) : ℝ)) := by
    rcases (pos u).eq_or_lt with hz | hu
    · simp [← hz]
    refine mul_le_mul_of_nonneg_left ?_ hu.le
    exact mean_bin_log _ (conditional_pos w pos X Z u hu) (b/2)
      (fun h : Hash b => conditionalMass w (fun v => h.map (X v)) Z (Z u) (h.map (X u)))
      (fun h => conditional_pos w pos (fun v => h.map (X v)) Z u hu)
      (bin_mass w pos X Z u)
  have total := sum_le_sum (s := univ) fun u _ => step u
  simp only [mul_sub, mul_one, sum_sub_distrib, one, ← mul_div_assoc,
    mul_sum, ← sum_div] at total
  rw [sum_comm] at total
  rw [← sub_le_iff_le_add, hashMean]
  simp_rw [given_point_loss w pos one]
  exact total

end Noncomputability.Sampling
end

/- Noncomputability.LossDistance -/
section
/-! # Expressing distance to the two extreme log losses -/

namespace Noncomputability.Sampling
open Finset
open scoped Classical

theorem point_loss_nonneg {Ω I W : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
    [DecidableEq W] (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u)
    (X : Ω → I) (Z : Ω → W) (u : Ω) (hu : 0 < w u) : 0 ≤ pointLoss w X Z u := by
  have h : conditionalMass w X Z (Z u) (X u) ≤ 1 :=
    (single_le_sum (fun x _ => conditional_nonneg w pos X Z (Z u) x)
      (mem_univ (X u))).trans (conditional_sum w pos X Z (Z u))
  simpa only [QIT.log2_one, neg_zero, pointLoss] using
    QIT.neg_log2_antitone_of_pos (conditional_pos w pos X Z u hu) h

/-- The identity includes the tail above the symbol width. -/
theorem loss_distance {b : ℕ} (even : 2 ∣ b) (r : ℝ) (hr : 0 ≤ r) :
    |r - (b : ℝ) * (1 - bit (decide (r ≤ (b : ℝ)/2)))| =
      2 * min r ((b/2 : ℕ) : ℝ) - r + 2 * max (r - b) 0 := by
  have half : ((b/2 : ℕ) : ℝ) = (b : ℝ)/2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    exact_mod_cast Nat.div_mul_cancel even
  rw [half]
  by_cases h : r ≤ (b : ℝ)/2
  · simp only [bit,decide_eq_true_eq,if_pos h,sub_self,mul_zero,sub_zero,abs_of_nonneg hr,
      min_eq_left h, max_eq_right (show r - (b:ℝ) ≤ 0 by linarith)]
    ring
  · simp only [bit,decide_eq_true_eq,if_neg h,sub_zero,mul_one,min_eq_right (le_of_not_ge h)]
    rcases le_total r (b:ℝ) with e | e
    · rw [abs_of_nonpos (sub_nonpos.mpr e),max_eq_right (sub_nonpos.mpr e)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr e),max_eq_left (sub_nonneg.mpr e)]
      ring

end Noncomputability.Sampling
end

/- Noncomputability.ConditionalTail -/
section
/-! # Upper tail of the conditional log loss of a binary word -/

namespace Noncomputability.Sampling
open Sharing Control Finset

variable {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W]

/-- Average a statistic of the two observations by conditioning on the
first one. The convention for a null row does not affect the average. -/
theorem conditional_average {I : Type} [Fintype I] [DecidableEq I] (w : Ω → ℝ)
    (pos : ∀ u, 0 ≤ w u) (X : Ω → I) (Z : Ω → W) (h : W → I → ℝ) :
    (∑ u, w u * h (Z u) (X u)) =
      ∑ z, law w Z z * ∑ x, conditionalMass w X Z z x * h z x := by
  let C (u) := (Z u,X u)
  have split (z x) : law w Z z * conditionalMass w X Z z x = law w C (z,x) := by
    by_cases zero : law w Z z = 0
    · rw [zero, zero_mul]
      refine le_antisymm (sum_nonneg fun u _ => ite_nonneg (pos u) le_rfl) ?_
      refine le_trans (b := law w Z z) (sum_le_sum fun u _ => ?_) zero.le
      by_cases hz : Z u = z
      · rw [if_pos hz]
        split <;> [exact le_rfl; exact pos u]
      · simp [C,hz]
    · exact mul_div_cancel₀ _ zero
  have joint : (∑ a : W × I, law w C a * h a.1 a.2) = ∑ u, w u * h (Z u) (X u) := by
    simp only [law, sum_mul]
    rw [sum_comm]
    simp [C]
  rw [← joint, Fintype.sum_prod_type]
  simp only [mul_sum, ← mul_assoc, split]

/-- Each possible word contributes at most two divided by the alphabet
size on its row. Thus the expected excess above b bits is at most two. -/
theorem conditional_tail {b : ℕ} (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u)
    (one : ∑ u, w u = 1) (X : Ω → Word b) (Z : Ω → W) :
    (∑ u, w u * max (pointLoss w X Z u - (b:ℝ)) 0) ≤ 2 := by
  let h (z x) := max (-QIT.log2 (conditionalMass w X Z z x) - (b : ℝ)) 0
  have row (z) : ∑ x, conditionalMass w X Z z x * h z x ≤ 2 := by
    refine le_trans (b := ∑ _ : Word b, 2/(2:ℝ)^b) (sum_le_sum fun x _ => ?_) ?_
    · rcases (conditional_nonneg w pos X Z z x).eq_or_lt with hx | hx
      · rw [← hx, zero_mul]
        positivity
      · exact loss_tail _ hx b
    · rw [sum_const, card_univ, nsmul_eq_mul, show (Fintype.card (Word b) : ℝ) = 2^b from by
          simp [Word, ZMod.card], mul_div_cancel₀ _ (by positivity)]
  refine (conditional_average w pos X Z h).trans_le ?_
  have total : ∑ z, law w Z z = 1 := by
    unfold law
    rw [sum_comm]
    simpa using one
  refine le_trans (b := ∑ z, law w Z z * 2) (sum_le_sum fun z _ => ?_) ?_
  · exact mul_le_mul_of_nonneg_left (row z) (sum_nonneg fun u _ => ite_nonneg (pos u) le_rfl)
  · rw [← sum_mul, total, one_mul]

end Noncomputability.Sampling
end

/- Noncomputability.HashSpread -/
section
/-! # From the entropy of a hash to the spread of conditional log losses -/

namespace Noncomputability.Sampling
open Finset Sharing
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

/-- One bit in the hash bound and two bits in the tail bound contribute
at most six bits in the estimate for an individual symbol. -/
theorem symbol_spread {Ω W : Type} [Fintype Ω] [Fintype W] [DecidableEq W] {b : ℕ}
    (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u) (one : ∑ u, w u = 1) (even : 2 ∣ b)
    (X : Ω → Word b) (Z : Ω → W) :
    (∑ u, w u * |pointLoss w X Z u -
      (b : ℝ)*(1 - bit (decide (pointLoss w X Z u ≤ (b : ℝ)/2)))|) ≤
      2 * (hashMean w X Z - given w X Z / 2) + 6 := by
  let r := pointLoss w X Z
  have step (u : Ω) :
      w u * |r u - (b : ℝ)*(1 - bit (decide (r u ≤ (b : ℝ)/2)))| =
        2*(w u * min (r u) ((b/2 : ℕ):ℝ)) - w u * r u +
          2*(w u * max (r u - b) 0) := by
    rcases (pos u).eq_or_lt with h | h
    · simp [← h]
    · rw [loss_distance even _ (point_loss_nonneg w pos X Z u h)]
      ring
  change (∑ u, w u * |r u - (b : ℝ)*(1 - bit (decide (r u ≤ (b : ℝ)/2)))|) ≤ _
  simp only [step, sum_add_distrib, sum_sub_distrib, ← mul_sum, r, given_point_loss w pos one]
  linarith only [hash_truncation w pos one X Z, conditional_tail w pos one X Z]

/-- Sum only over unrevealed positions. No independence between input
symbols is assumed. -/
theorem hash_spread {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (even : 2 ∣ b) (A C : Masks n) :
    spread q A C ≤ 2 * hashExcess q A C + 6*n := by
  let Z := fun z : Arrays b n => (retain z.1 A,retain z.2 C)
  have h := sum_le_sum (s := Aᶜ) fun i _ =>
    symbol_spread q pos one even (fun z => z.1 i) Z
  rw [sum_comm, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  have size : (Aᶜ.card : ℝ) ≤ n := by exact_mod_cast
    (show Aᶜ.card ≤ n by simpa only [Fintype.card_fin] using card_le_univ Aᶜ)
  unfold spread
  simp_rw [mul_sum]
  exact h.trans (add_le_add le_rfl (by linarith only [size]))

end Noncomputability.Sampling
end

/- Noncomputability.LossVolume -/
section
/-! # Lower bound on the volume of likely symbols -/

namespace Noncomputability.Sampling
open Finset
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

/-- Charge each unrevealed position to a hit or to its own log loss.
The spread pays for the deviation of each loss from zero or b. -/
theorem loss_volume {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (A C : Masks n) :
    (Aᶜ.card : ℝ)*b ≤ volume q (fun z => hits A (likely q A) z C) +
      (∑ i ∈ Aᶜ, given q (fun z => z.1 i) (fun z => (retain z.1 A, retain z.2 C))) +
      spread q A C := by
  let f := fun z i => likely q A z i C
  have count (z) : (∑ i ∈ Aᶜ, bit (f z i)) = ((hits A (likely q A) z C).card : ℝ) :=
    sum_boole _ _
  have bound (z : Arrays b n) :
      (Aᶜ.card : ℝ)*b ≤ ((hits A (likely q A) z C).card : ℝ)*b +
        (∑ i ∈ Aᶜ, symbolLoss q A C i z) +
        ∑ i ∈ Aᶜ, |symbolLoss q A C i z - (b : ℝ) * (1 - bit (f z i))| := by
    have h (i : Fin n) : (b : ℝ) ≤ bit (f z i)*b + symbolLoss q A C i z +
        |symbolLoss q A C i z - (b : ℝ) * (1 - bit (f z i))| := by
      linarith only [neg_le_abs (symbolLoss q A C i z - (b : ℝ) * (1 - bit (f z i)))]
    have sum := sum_le_sum (s := Aᶜ) (fun i _ => h i)
    rwa [sum_const, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, ← sum_mul, count] at sum
  have h := sum_le_sum (s := univ) (fun z _ => mul_le_mul_of_nonneg_left (bound z) (pos z))
  rw [← sum_mul, one, one_mul] at h
  simp only [mul_add, sum_add_distrib] at h
  have avg :
      (∑ i ∈ Aᶜ, given q (fun z => z.1 i) (fun z => (retain z.1 A, retain z.2 C))) =
      ∑ z, q z * ∑ i ∈ Aᶜ, symbolLoss q A C i z := by
    simp_rw [given_point_loss q pos one, mul_sum]
    rw [sum_comm]
    rfl
  rw [avg]
  exact h

end Noncomputability.Sampling
end

/- Noncomputability.VolumeSample -/
section
/-! # How many positions must be predictable? -/

namespace Noncomputability.Sampling
open Control Finset
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

/-- Fix the second sample and expose a uniform subset of the first array.
Flipping the exposure of one position bounds the total log loss. The
widths of the two complementary subsets then cancel in the sum. -/
theorem volume_sample {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (L : ℝ) (dy : (n : ℝ)*b - bits (law q Prod.snd) ≤ L)
    (C : Masks n) :
    (∑ _ : Masks n, (C.card : ℝ)*b) ≤
      ∑ A : Masks n, (volume q (fun z => hits A (likely q A) z C) +
        given q (fun z => retain z.2 C) (fun z => retain z.1 A) + spread q A C + L) := by
  let width := fun A : Masks n => (A.card : ℝ)*b
  let e : Equiv.Perm (Masks n) := ⟨fun A => Aᶜ, fun A => Aᶜ, compl_compl, compl_compl⟩
  have eq : (∑ A, width Aᶜ) = ∑ A, width A := Equiv.sum_comp e width
  unfold width at eq
  have hl := sum_le_sum (s := univ) (fun A _ => loss_volume q pos one A C)
  have hf := flip_entropy q pos one Prod.fst (fun z => retain z.2 C)
  have hr := sum_le_sum (s := univ) (fun A _ => (fixed_reveal q pos one A C).1)
  have hd := sum_le_sum (s := (univ : Finset (Masks n))) (fun _ _ => dy)
  simp only [sum_add_distrib, sum_sub_distrib] at hl hr hd ⊢
  linarith only [eq,hl,hf,hr,hd]

end Noncomputability.Sampling
end

/- Noncomputability.VolumeFrame -/
section
/-! # Averaging over the two independent test masks -/

namespace Noncomputability.Sampling
open Control Finset
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000

/-- A one-sided bound on the observed entropy is enough for the volume
lower bound. The losses are the deficit of the second array, the error
in the observed entropy and the spread. -/
theorem volume_frame {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (L : ℝ) (dy : (n : ℝ)*b - bits (law q Prod.snd) ≤ L)
    (est : LocalEstimates q L) (c : Pattern) :
    (∑ t : Frame n, budget b c t) - Fintype.card (Frame n) * (3*L) ≤
      ∑ t, volume q (found (likely q) c t) := by
  have total : (∑ t : Frame n, 2 * budget b c t) ≤
      ∑ t : Frame n, (volume q (found (likely q) c t) + observedCost q c t +
        spread q t.1 (sample c t) + L) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun s _ => ?_
    have eq (A : Masks n) :
        2 * budget b c (A,s) = ((cell c s.1 s.2).card : ℝ)*b := by
      unfold budget sample
      ring
    simp only [eq]
    exact volume_sample q pos one L dy (cell c s.1 s.2)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul] at total
  linarith only [total, (est c).1, (est c).2]

end Noncomputability.Sampling
end

/- Noncomputability.GivenLogBound -/
section
/-! # Conditional entropy is bounded by the expected logarithmic loss -/

namespace Noncomputability.Sampling
open Control Finset

/-- Compare a joint atom x with the prediction m r, where m is the
probability of the conditioning label. -/
private theorem log_atom (x m r : ℝ) (hx : 0 ≤ x) (hm : x ≤ m) (hr : 0 ≤ r)
    (support : 0 < x → 0 < r) :
    x * QIT.log2 m ≤ x * QIT.log2 x + x * (-QIT.log2 r) + (m * r - x) / Real.log 2 := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa using div_nonneg (mul_nonneg hm hr) (Real.log_pos one_lt_two).le
  have pm := h.trans_le hm
  have pr := support h
  have a := Real.log_le_sub_one_of_pos (div_pos (mul_pos pm pr) h)
  rw [Real.log_div (mul_pos pm pr).ne' h.ne', Real.log_mul pm.ne' pr.ne'] at a
  replace a := mul_le_mul_of_nonneg_left a hx
  rw [mul_sub x (m*r/x), mul_div_cancel₀ _ h.ne', mul_one] at a
  simp only [QIT.log2, ← neg_div, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [a]) (Real.log_pos one_lt_two).le

private theorem average_law {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
    (w : Ω → ℝ) (X : Ω → I) (h : I → ℝ) :
    ∑ i, law w X i * h i = ∑ u, w u * h (X u) := by
  simp only [law, sum_mul]
  rw [sum_comm]
  simp

/-- A prediction may have total mass below one on each row. Only
the values attained by samples of positive mass need positive predictions. -/
theorem given_log_bound {Ω I W : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
    [Fintype W] [DecidableEq W] (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u) (one : ∑ u, w u = 1)
    (X : Ω → I) (Z : Ω → W) (r : W → I → ℝ) (nn : ∀ z i, 0 ≤ r z i)
    (mass : ∀ z, ∑ i, r z i ≤ 1) (support : ∀ u, 0 < w u → 0 < r (Z u) (X u)) :
    given w X Z ≤ ∑ u, w u * (-QIT.log2 (r (Z u) (X u))) := by
  let c (u) := (Z u, X u)
  let p := law w c
  let m := law w Z
  have hp (a) : 0 ≤ p a := sum_nonneg fun u _ => ite_nonneg (pos u) le_rfl
  have hm (z) : 0 ≤ m z := sum_nonneg fun u _ => ite_nonneg (pos u) le_rfl
  have le (a) : p a ≤ m a.1 := by
    refine sum_le_sum fun u _ => ?_
    by_cases h : c u = a
    · subst a
      simp [c]
    · rw [if_neg h]
      exact ite_nonneg (pos u) le_rfl
  have good (a) : 0 < p a → 0 < r a.1 a.2 := by
    intro h
    by_contra bad
    apply h.not_ge
    refine sum_nonpos fun u _ => ?_
    split
    · next e =>
      exact le_of_not_gt fun hu => bad (e ▸ show 0 < r (c u).1 (c u).2 from support u hu)
    · exact le_rfl
  have tp : ∑ a, p a = 1 := by simpa [p, one] using average_law w c (fun _ => 1)
  have tm : ∑ z, m z = 1 := by simpa [m, one] using average_law w Z (fun _ => 1)
  have ref : ∑ a : W × I, m a.1 * r a.1 a.2 ≤ 1 := by
    rw [Fintype.sum_prod_type]
    refine le_trans (b := ∑ z, m z) (sum_le_sum fun z _ => ?_) tm.le
    dsimp only
    rw [← mul_sum]
    exact mul_le_of_le_one_right (hm z) (mass z)
  have compare := sum_le_sum (s := univ) fun a _ =>
    log_atom _ _ _ (hp a) (le a) (nn a.1 a.2) (good a)
  have left : ∑ a : W × I, p a * QIT.log2 (m a.1) = ∑ z, m z * QIT.log2 (m z) :=
    (average_law w c (fun a => QIT.log2 (m a.1))).trans
      (average_law w Z (fun z => QIT.log2 (m z))).symm
  have right : ∑ a : W × I, p a * (-QIT.log2 (r a.1 a.2)) =
      ∑ u, w u * (-QIT.log2 (r (Z u) (X u))) :=
    average_law w c (fun a => -QIT.log2 (r a.1 a.2))
  rw [left, sum_add_distrib, sum_add_distrib, right, ← sum_div, sum_sub_distrib, tp] at compare
  have corr := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ref) (Real.log_pos one_lt_two).le
  have xlog (x) : QIT.xlog2 x = x * QIT.log2 x := by by_cases h : x = 0 <;> simp [QIT.xlog2,h]
  change bits p - bits m ≤ _
  simp only [bits, xlog]
  linarith only [compare, corr]

end Noncomputability.Sampling
end

/- Noncomputability.PointSelection -/
section
/-! # Conditional entropy of a selectively reported symbol -/

namespace Noncomputability.Sampling
open Finset

private theorem half_loss {a r : ℝ} (ha : 0 < a) (hr : a / 2 ≤ r) :
    -QIT.log2 r ≤ 1 + (-QIT.log2 a) := by
  refine (QIT.neg_log2_antitone_of_pos (half_pos ha) hr).trans ?_
  rw [div_eq_mul_one_div, QIT.log2_mul ha.ne' (by norm_num), QIT.log2_one_div,
    QIT.log2_two]
  exact le_of_eq (by ring)

/-- Charge one bit for whether the symbol is reported. The choice may
depend on the whole sample, including the symbol itself. -/
theorem selected_symbol {Ω I W : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
    [Fintype W] [DecidableEq W] (w : Ω → ℝ) (pos : ∀ u, 0 ≤ w u) (one : ∑ u, w u = 1)
    (X : Ω → I) (Z : Ω → W) (zero : I) (B : Ω → Bool) :
    given w (fun u => if B u then X u else zero) Z ≤
      1 + ∑ u, w u * (if B u then pointLoss w X Z u else 0) := by
  let Y (u) := if B u then X u else zero
  let r (z : W) (i : I) := (conditionalMass w X Z z i + if i = zero then 1 else 0) / 2
  let a (u) := if B u then conditionalMass w X Z (Z u) (X u) else 1
  have nn (z i) : 0 ≤ r z i :=
    div_nonneg (add_nonneg (conditional_nonneg w pos X Z z i) (ite_nonneg zero_le_one le_rfl))
      zero_le_two
  have mass (z) : ∑ i, r z i ≤ 1 := by
    unfold r
    rw [← sum_div, sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, if_true]
    linarith only [conditional_sum w pos X Z z]
  have ha (u) (p : 0 < w u) : 0 < a u :=
    ite_pos (conditional_pos w pos X Z u p) zero_lt_one
  have lower (u) : a u / 2 ≤ r (Z u) (Y u) := by
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    by_cases h : B u = true
    · simp only [a, Y, h, if_true]
      exact le_add_of_nonneg_right (ite_nonneg zero_le_one le_rfl)
    · simp only [a, Y, if_neg h, if_true]
      exact le_add_of_nonneg_left (conditional_nonneg w pos X Z _ _)
  have support (u) (p : 0 < w u) : 0 < r (Z u) (Y u) := (half_pos (ha u p)).trans_le (lower u)
  refine (given_log_bound w pos one Y Z r nn mass support).trans ?_
  calc
    _ ≤ ∑ u, w u * (1 + (if B u then pointLoss w X Z u else 0)) := by
      refine sum_le_sum fun u _ => ?_
      rcases (pos u).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      apply mul_le_mul_of_nonneg_left _ (pos u)
      have cost := half_loss (ha u h) (lower u)
      by_cases hb : B u = true <;> simpa [a, hb, pointLoss, QIT.log2_one] using cost
    _ = _ := by simp only [mul_add, mul_one, sum_add_distrib, one]

end Noncomputability.Sampling
end

/- Noncomputability.SelectedHits -/
section
/-! # Entropy cost of reporting the likely symbols -/

namespace Noncomputability.Sampling
open Sharing Finset

/-- Charge one bit per coordinate for the selection decision. At the
selected coordinates the absolute deviation in the spread dominates
the conditional log loss of the symbol. -/
theorem selected_hits {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (c : Pattern) (t : Frame n) :
    foundCost q (likely q) c t ≤ (n : ℝ) + spread q t.1 (sample c t) := by
  let S := sample c t
  let Y (z : Arrays b n) := retain z.1 (found (likely q) c t z)
  let Z (z : Arrays b n) := (retain z.1 t.1, retain z.2 S)
  have entry (i : Fin n) : given q (fun z => Y z i) Z ≤ 1 +
      ∑ z, q z * (if i ∈ found (likely q) c t z then symbolLoss q t.1 S i z else 0) := by
    simpa only [decide_eq_true_eq, Y, retain, symbolLoss, Z] using
      selected_symbol q pos one (fun z => z.1 i) Z (0 : Word b)
        (fun z => decide (i ∈ found (likely q) c t z))
  refine (given_vector q pos one Y Z).trans ((sum_le_sum fun i _ => entry i).trans ?_)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sum_comm]
  refine add_le_add le_rfl (sum_le_sum fun z _ => ?_)
  rw [← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter]
  refine mul_le_mul_of_nonneg_left ?_ (pos z)
  have sub : found (likely q) c t z ⊆ t.1ᶜ := filter_subset _ _
  refine le_trans (sum_le_sum fun i hi => ?_)
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _))
  have hit : likely q t.1 z i (sample c t) = true := (mem_filter.mp hi).2
  simpa only [S, bit, hit, if_true, sub_self, mul_zero, sub_zero] using
    (le_abs_self (symbolLoss q t.1 S i z))

end Noncomputability.Sampling
end

/- Noncomputability.AverageReveal -/
section
/-! # Averaging the reveal estimate over a mask and its complement -/

namespace Noncomputability.Sampling
open Control Finset

/-- Complementing the first mask exchanges the two conditional costs
while preserving the sample drawn from the second array. Thus the
one-sided estimate on the observed entropy also gives the lower bound. -/
theorem average_reveal {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (L : ℝ) (hn : (n : ℝ) ≤ L)
    (dx : (n : ℝ)*b - bits (law q Prod.fst) ≤ L)
    (dy : (n : ℝ)*b - bits (law q Prod.snd) ≤ L)
    (est : LocalEstimates q L) (c : Pattern) :
    |(∑ t, observedCost q c t) - ∑ t : Frame n, budget b c t| ≤
      Fintype.card (Frame n) * (4*L) ∧
    (∑ t : Frame n, dependence q t.1 (sample c t)) ≤ Fintype.card (Frame n) * (4*L) := by
  let C : Equiv.Perm (Masks n) := ⟨fun s => sᶜ, fun s => sᶜ, compl_compl, compl_compl⟩
  let rev : Equiv.Perm (Frame n) := Equiv.prodCongr C (Equiv.refl _)
  have low : 0 ≤ ∑ t : Frame n, dependence q t.1 (sample c t) :=
    sum_nonneg fun t _ => (fixed_reveal q pos one t.1 (sample c t)).2.1
  have per (t : Frame n) : dependence q t.1 (sample c t) ≤
      observedCost q c t + observedCost q c (rev t) - 2 * budget b c t + 2 * L := by
    refine (fixed_reveal q pos one t.1 (sample c t)).2.2.trans ?_
    rw [show 2 * budget b c t = ((sample c t).card : ℝ) * b by unfold budget; ring,
      two_mul L, ← add_assoc]
    exact add_le_add (add_le_add le_rfl dx) dy
  have upper := sum_le_sum (s := univ) fun t _ => per t
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, Equiv.sum_comp rev (observedCost q c),
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at upper
  have nn : 0 ≤ (Fintype.card (Frame n) : ℝ) * L :=
    mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg n).trans hn)
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith only [low, upper, nn]
  · linarith only [(est c).1, nn]
  · linarith only [(est c).1, upper]

end Noncomputability.Sampling
end

/- Noncomputability.FreshLaw -/
section
/-! # An independent uniform set on an extended probability space -/

namespace Noncomputability.Sampling
open Control Finset

/-- A permutation chosen from the old sample preserves the fresh uniform
law and its independence of any observation of that sample. -/
theorem fresh_law {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A] {n : ℕ}
    (w : Ω → ℝ) (z : Ω → A) (e : Ω → Equiv.Perm (Finset (Fin n))) :
    law (fun t : Ω × Finset (Fin n) => w t.1 / Fintype.card (Finset (Fin n)))
      (fun t => (z t.1,e t.1 t.2)) =
      fun t => law w z t.1 / Fintype.card (Finset (Fin n)) := by
  funext ⟨a,S⟩
  rw [law, law, Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : z x = a <;> simp [h, Equiv.apply_eq_iff_eq_symm_apply]

/-- Forgetting the new set recovers the original observed law. -/
theorem fresh_marginal {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A] {n : ℕ}
    (w : Ω → ℝ) (z : Ω → A) :
    law (fun t : Ω × Finset (Fin n) => w t.1 / Fintype.card (Finset (Fin n)))
      (fun t => z t.1) = law w z := by
  funext a
  rw [law, law, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : z x = a
  · simp only [h, if_true, sum_const, card_univ, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (by positivity)
  · simp [h]

end Noncomputability.Sampling
end

/- Noncomputability.AdaptiveExtension -/
section
/-! # Reduction of random set choices to one finite extension of the array law -/

namespace Noncomputability.Sampling
open Control Survival Finset

/-- Conditional entropy is unchanged when both observations are evaluated
under the distribution of their common input. -/
theorem given_law {Ω T I J : Type} [Fintype Ω] [Fintype T] [DecidableEq T]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (w : Ω → ℝ) (z : Ω → T) (f : T → I) (g : T → J) :
    given (law w z) f g = given w (fun ω => f (z ω)) (fun ω => g (z ω)) := by
  unfold given
  rw [observe_twice, observe_twice]

/-- A single permutation rule works on every finite extension exactly when
it works on all joint distributions of the arrays and the selected set.
The rule only receives the pair of arrays in either formulation. -/
theorem matched_iff {b n : ℕ} (q : Rows b n × Rows b n → ℝ) (cost : ℝ) :
    Matched q cost ↔
      ∃ π : Rows b n × Rows b n → Equiv.Perm (Fin n),
      ∀ P : (Rows b n × Rows b n) × Finset (Fin n) → ℝ,
        (∀ ω, 0 ≤ P ω) → (∑ ω, P ω) = 1 → law P Prod.fst = q →
        let T := fun ω : (Rows b n × Rows b n) × Finset (Fin n) => ω.2.image (π ω.1).symm
        let X := fun ω : (Rows b n × Rows b n) × Finset (Fin n) => retain ω.1.1 (T ω)
        let Y := fun ω : (Rows b n × Rows b n) × Finset (Fin n) => retain ω.1.2 ω.2
        given P X (fun ω => (Y ω,T ω,ω.2)) + given P Y (fun ω => (X ω,T ω,ω.2)) ≤ cost := by
  constructor
  · rintro ⟨π,hπ⟩
    exact ⟨π, fun P hp one hz => hπ _ P Prod.fst hp one hz Prod.snd⟩
  · rintro ⟨π,hπ⟩
    refine ⟨π, ?_⟩
    intro Ω _ w z hw one hz S
    let t (ω : Ω) := (z ω,S ω)
    have pos (u) : 0 ≤ law w t u := sum_nonneg fun ω _ => ite_nonneg (hw ω) le_rfl
    have mass : ∑ u, law w t u = 1 := by
      unfold law
      rw [sum_comm]
      simpa using one
    have fst : law (law w t) Prod.fst = q := (observe_twice w t Prod.fst).trans hz
    have bound := hπ (law w t) pos mass fst
    simp only [given_law] at bound
    exact bound

end Noncomputability.Sampling
end

/- Noncomputability.FreshPrediction -/
section
/-! # Applying uniform prediction after a sample-dependent permutation -/

namespace Noncomputability.Sampling
open Control Finset

theorem fresh_probability {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (pos : ∀ ω, 0 ≤ w ω) (one : ∑ ω, w ω = 1) (n : ℕ) :
    (∀ t, 0 ≤ fresh w n t) ∧ (∑ t, fresh w n t) = 1 := by
  refine ⟨fun t => div_nonneg (pos t.1) (by positivity), ?_⟩
  rw [Fintype.sum_prod_type]
  refine Eq.trans (sum_congr rfl fun ω _ => ?_) one
  simp only [fresh, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by positivity)

/-- The fresh set does not change the conditional entropy of two
observations of the original sample. -/
theorem fresh_given {Ω A B : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (w : Ω → ℝ) (n : ℕ) (X : Ω → A) (Y : Ω → B) :
    given (fresh w n) (fun t => X t.1) (fun t => Y t.1) = given w X Y := by
  unfold given fresh
  rw [fresh_marginal w (fun ω => (Y ω,X ω)), fresh_marginal w Y]

/-- The permutation may depend on the full sample. Its output is still
a uniform set independent of the two arrays, so the same predictor works. -/
theorem fresh_prediction {b n : ℕ} {q : Arrays b n → ℝ} {j : Routing b n} {L : ℝ}
    (h : Predicts q j L) {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (z : Ω → Arrays b n)
    (hz : law w z = q) (e : Ω → Equiv.Perm (Finset (Fin n))) :
    let S := fun t : Ω × Finset (Fin n) => e t.1 t.2
    given (fresh w n) (fun t => retain (z t.1).1 (sources (j (z t.1)) (S t)))
      (fun t => (retain (z t.1).2 (S t), S t)) ≤ L := by
  intro S
  let Z (t : Ω × Finset (Fin n)) := (z t.1,S t)
  have eq : law (fresh w n) Z = fresh q n :=
    (fresh_law w z e).trans (congrArg (fun a => fresh a n) hz)
  unfold Predicts at h
  rw [← eq, given_law] at h
  exact h

end Noncomputability.Sampling
end

/- Noncomputability.FreshCondition -/
section
/-! # Conditioning on the value of a uniform sample -/

namespace Noncomputability.Sampling
open Control Finset
set_option synthInstance.maxSize 8192

variable {Ω I J W : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]
    (q : Ω → ℝ) (pos : ∀ z, 0 ≤ q z) (one : ∑ z, q z = 1) (n : ℕ)

include one in
theorem fresh_rows (X : Ω × Finset (Fin n) → I) :
    given (fresh q n) X Prod.snd =
      (∑ S, bits (law q (fun z => X (z,S)))) / (Fintype.card (Finset (Fin n)) : ℝ) := by
  let N := (Fintype.card (Finset (Fin n)) : ℝ)
  refine (given_rows _ _ _ (fun _ => N⁻¹) (fun S => law q (fun z => X (z,S))) ?_ ?_).trans ?_
  · intro S i
    unfold law
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [Prod.mk.injEq, ite_and]
    rw [sum_ite_eq', if_pos (mem_univ S)]
    simp [fresh,N,mul_ite,div_eq_inv_mul]
  · intro S
    unfold law
    rw [sum_comm]
    simpa using one
  · rw [← mul_sum, div_eq_inv_mul]

include pos one in
/-- A side label that records both the sample and the conditioning
variable can use any encoding with the right fibers. -/
theorem fresh_condition (X : Ω × Finset (Fin n) → I) (Y : Ω × Finset (Fin n) → J)
    (Z : Ω × Finset (Fin n) → W)
    (fibers : ∀ u v, Z u = Z v ↔ u.2 = v.2 ∧ Y u = Y v) :
    given (fresh q n) X Z =
      (∑ S, given q (fun z => X (z,S)) (fun z => Y (z,S))) /
        (Fintype.card (Finset (Fin n)) : ℝ) := by
  let P := fresh q n
  obtain ⟨pp,po⟩ := fresh_probability q pos one n
  let H := fun t => (Y t,X t)
  have eq : bits (law P (fun t => (Z t,X t))) = bits (law P (fun t => (t.2,H t))) := by
    apply le_antisymm
    · apply determined_bits P pp po
      intro u v h
      simpa only [H,Prod.mk.injEq, fibers,and_assoc] using h
    · apply determined_bits P pp po
      intro u v h
      simpa only [H,Prod.mk.injEq, fibers,and_assoc] using h
  have base : bits (law P Z) = bits (law P (fun t => (t.2,Y t))) := by
    apply le_antisymm
    · exact determined_bits P pp po _ _ fun u v h => (fibers u v).mpr (Prod.mk.inj h)
    · exact determined_bits P pp po _ _ fun u v h => Prod.ext ((fibers u v).mp h).1 ((fibers u v).mp h).2
  calc
    _ = given P H Prod.snd - given P Y Prod.snd := by
      change bits (law P (fun t => (Z t,X t))) - bits (law P Z) = _
      rw [eq,base]
      unfold given
      ring
    _ = _ := by
      rw [fresh_rows q one n H, fresh_rows q one n Y, ← sub_div, ← sum_sub_distrib]
      rfl

end Noncomputability.Sampling
end

/- Noncomputability.HitAverage -/
section
/-! # Averaging the entropy of the hit tuple over the fresh set -/

namespace Noncomputability.Sampling
open Control Survival Finset
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {b n : ℕ}

/-- The three independent masks have the same number of possible values. -/
theorem frame_card (n : ℕ) :
    (Fintype.card (Frame n) : ℝ) = (Fintype.card (Masks n) : ℝ)^3 := by
  simp only [Frame, Fintype.card_prod, Nat.cast_mul]
  ring

/-- At the pattern selecting the first sample, disintegrating over the
public mask recovers the conditional entropy in the hit cost. -/
theorem hit_average (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z) (one : ∑ z, q z = 1)
    (f : Masks n → Hit b n) (L : ℝ) (bounds : CellBounds q f L) :
    let N := (Fintype.card (Masks n) : ℝ)
    (∑ A, hitCost q A (f A)) ≤ 2*N*L + 7 * ∑ A, testCost q A (f A) := by
  intro N
  let c : Pattern := fun x _ => x
  let J := fun (A : Masks n) (t : Arrays b n × Masks n) => retain t.1.1 (hits A (f A) t.1 t.2)
  let Z := fun (A : Masks n) (t : Arrays b n × Masks n) => (retain t.1.1 A,retain t.1.2 t.2)
  let K := fun (A : Masks n) S => given q (fun z => J A (z,S)) (fun z => Z A (z,S))
  have cost (A : Masks n) : hitCost q A (f A) =
      splitCost q A + (∑ S, K A S)/N + 7*testCost q A (f A) := by
    have h := fresh_condition q pos one n (J A) (Z A)
      (fun t => ((retain t.1.2 t.2,t.2),retain t.1.1 A)) (by
        intro u v
        simp only [Z,Prod.mk.injEq]
        exact ⟨fun h => ⟨h.1.2,h.2,h.1.1⟩, fun h => ⟨⟨h.2.2,h.1⟩,h.2.1⟩⟩)
    exact congrArg (fun r => splitCost q A + r + 7*testCost q A (f A)) h
  have eq (A S T : Masks n) : foundCost q f c (A,S,T) = K A S := by
    have sel : sample c (A,S,T) = S := by ext i; simp [sample, c, cell]
    simp only [foundCost,found,sel,K,J,Z]
  have est := (bounds.2 c).2.2
  rw [show (∑ t, foundCost q f c t) = N * ∑ A, ∑ S, K A S from by
    unfold Frame
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, eq, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, N]] at est
  have bound : (∑ A, ∑ S, K A S)/N ≤ N*L := by
    have hcard := frame_card n
    change N * (∑ A, ∑ S, K A S) ≤ (Fintype.card (Frame n) : ℝ)*L at est
    rw [hcard] at est
    have hn : 0 < N := by unfold N; positivity
    rw [div_le_iff₀ hn]
    apply le_of_mul_le_mul_left _ hn
    exact est.trans_eq (by change N^3*L = _; ring)
  simp_rw [cost, sum_add_distrib, ← sum_div, ← mul_sum]
  have split : (∑ A, splitCost q A) ≤ N * L := bounds.1
  linarith only [bound,split]

end Noncomputability.Sampling
end

/- Noncomputability.SplitAverage -/
section
/-! # Averaging the dependence of complementary first-array observations -/

namespace Noncomputability.Sampling
open Finset

variable {b n : ℕ} (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z) (one : ∑ z, q z = 1)
include pos one

private theorem condition_sample {I : Type} [Fintype I] [DecidableEq I] (X : Arrays b n → I) :
    given (fresh q n) (fun t => X t.1) (fun t => (retain t.1.2 t.2,t.2)) =
      (∑ S : Masks n, given q X (fun z => retain z.2 S)) / Fintype.card (Masks n) :=
  fresh_condition q pos one n (fun t => X t.1) (fun t => retain t.1.2 t.2)
    (fun t => (retain t.1.2 t.2,t.2)) (fun _ _ => by simp only [Prod.mk.injEq, and_comm])

/-- Conditioning on the sampled set averages each of the three entropy
terms in the mutual information over fixed sets. -/
theorem split_mean (A : Masks n) :
    splitCost q A = (∑ S, dependence q A S) / Fintype.card (Masks n) := by
  let X (z : Arrays b n) := retain z.1 A
  let Y (z : Arrays b n) := retain z.1 Aᶜ
  have h := congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (condition_sample q pos one X) (condition_sample q pos one Y))
    (condition_sample q pos one (fun z => (X z,Y z)))
  rw [← add_div, ← sub_div, ← sum_add_distrib, ← sum_sub_distrib] at h
  exact h

/-- For the pattern selecting the first sample the second sample is
unused, so its multiplicity cancels in the averaged bound. -/
theorem split_average (L : ℝ)
    (avg : (∑ t : Frame n, dependence q t.1 (sample (fun x _ => x) t)) ≤
      Fintype.card (Frame n) * L) :
    (∑ A, splitCost q A) ≤ Fintype.card (Masks n) * L := by
  let N := (Fintype.card (Masks n) : ℝ)
  have hn : 0 < N := by unfold N; positivity
  have sel (A S T : Masks n) : sample (fun x _ => x) (A,S,T) = S := by
    ext i
    simp [sample,cell]
  have samples : (∑ t : Frame n, dependence q t.1 (sample (fun x _ => x) t)) =
      N * ∑ A, ∑ S, dependence q A S := by
    simp only [Frame, Fintype.sum_prod_type, sel, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, N]
  rw [samples, frame_card] at avg
  simp_rw [split_mean q pos one, ← sum_div]
  rw [div_le_iff₀ hn]
  apply le_of_mul_le_mul_left _ hn
  exact avg.trans_eq (by unfold N; ring)

end Noncomputability.Sampling
end

/- Noncomputability.FivePartitions -/
section
/-! # Five partitions enforcing the membership identities -/

namespace Noncomputability.Sampling
open Finset

private def c00 : Pattern := fun x y => !x && !y
private def c01 : Pattern := fun x y => !x && y
private def c10 : Pattern := fun x y => x && !y
private def c11 : Pattern := fun x y => x && y
private def blank : Pattern := fun _ _ => false

private def tests : Fin 5 → Fin 4 → Pattern :=
  ![![c00,c01,c10,c11],
    ![fun x _ => x,c00,c01,blank],
    ![fun _ y => y,c00,c10,blank],
    ![fun x y => x ^^ y,c00,c11,blank],
    ![fun x _ => !x,c10,c11,blank]]

private theorem bit_nonneg (x : Bool) : 0 ≤ bit x := by
  cases x <;> simp [bit]

private theorem bit_injective : Function.Injective bit := by
  intro x y
  cases x <;> cases y <;> simp [bit]

private theorem tests_parts (k : Fin 5) : parts (tests k) := by
  have one (x y) : ∑ i, bit (tests k i x y) = 1 := by
    have counts : ∀ j x y, (tests j 0 x y).toNat + (tests j 1 x y).toNat +
        (tests j 2 x y).toNat + (tests j 3 x y).toNat = 1 := by decide
    have cast (a : Bool) : bit a = (a.toNat : ℝ) := by cases a <;> simp [bit]
    rw [Fin.sum_univ_four, cast, cast, cast, cast, ← Nat.cast_add, ← Nat.cast_add,
      ← Nat.cast_add, counts, Nat.cast_one]
  refine ⟨one, ?_⟩
  intro i j ne x y hi hj
  have two : ∑ a ∈ ({i,j} : Finset (Fin 4)), bit (tests k a x y) ≤
      ∑ a, bit (tests k a x y) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => bit_nonneg _)
  rw [sum_insert (by simp [ne]), sum_singleton, hi, hj, one] at two
  simp [bit] at two
  linarith only [two]

/-- The two tests for a bit and its complement force the value on the
empty cell to be zero. The other values then follow from the cell sums. -/
private theorem consistent (a b c d e s t x z : Bool)
    (all : bit a + bit b + bit c + bit d = 1)
    (hs : bit s + bit a + bit b + bit e = 1)
    (ht : bit t + bit a + bit c + bit e = 1)
    (hx : bit x + bit a + bit d + bit e = 1)
    (hz : bit z + bit c + bit d + bit e = 1) :
    x = (s ^^ t) ∧ d = (s && t) ∧ z = !s := by
  have he : bit e = 0 := by
    cases e
    · rfl
    · have h : bit true = 1 := rfl
      linarith only [all, hs, hz, h, bit_nonneg s, bit_nonneg z]
  have hd : bit d = bit (s && t) := by
    have l : bit d ≤ bit s := by linarith only [all,hs,he,bit_nonneg c]
    have r : bit d ≤ bit t := by linarith only [all,ht,he,bit_nonneg b]
    have u : bit s + bit t ≤ 1 + bit d := by linarith only [all,hs,ht,he,bit_nonneg a]
    have lo := bit_nonneg d
    cases s <;> cases t <;> simp only [Bool.and_self, Bool.false_and, Bool.true_and,
      show bit false = 0 from rfl, show bit true = 1 from rfl] at l r u ⊢ <;> linarith
  have hx' : bit x = bit s + bit t - 2 * bit (s && t) := by
    linarith only [all, hs, ht, hx, he, hd]
  have hz' : bit z = 1 - bit s := by linarith only [all, hs, hz, he]
  refine ⟨bit_injective ?_, bit_injective hd, bit_injective ?_⟩
  · rw [hx']
    cases s <;> cases t <;> simp [bit]
    linarith
  · rw [hz']
    cases s <;> simp [bit]

/-- Each failed Boolean-algebra identity witnesses a failed partition.
The five fixed partitions do not depend on the candidate function. -/
theorem five_partitions :
    ∃ C : Fin 5 → Fin 4 → Pattern, (∀ k, parts (C k)) ∧
      ∀ g : Pattern → Bool, badCells g ≤ ∑ k, badPart g (C k) := by
  refine ⟨tests, tests_parts, fun g => ?_⟩
  have nonneg (k : Fin 5) (_ : k ∈ univ) : 0 ≤ badPart g (tests k) := by
    unfold badPart
    split <;> simp
  by_cases ok : ∀ k, ∑ i, bit (g (tests k i)) = 1
  · simp only [Fin.sum_univ_four] at ok
    have h := consistent (g c00) (g c01) (g c10) (g c11) (g blank)
      (g (fun x _ => x)) (g (fun _ y => y)) (g (fun x y => x ^^ y)) (g (fun x _ => !x))
      (ok 0) (ok 1) (ok 2) (ok 3) (ok 4)
    unfold c11 at h
    rw [badCells, if_pos h]
    exact sum_nonneg nonneg
  · obtain ⟨k,hk⟩ := not_forall.mp ok
    refine le_trans ?_ (single_le_sum nonneg (mem_univ k))
    rw [badPart, if_neg hk, badCells]
    split <;> simp

end Noncomputability.Sampling
end

/- Noncomputability.PartError -/
section
/-! # Testing whether exactly one part is selected -/

namespace Noncomputability.Sampling
open Finset
open scoped symmDiff

/-- The five relevant unions of cells give the two samples, their
symmetric difference, their intersection and the first complement. -/
theorem cells_bad {n : ℕ} (f : Finset (Fin n) → Bool) (S T : Finset (Fin n)) :
    badCells (fun c => f (cell c S T)) = bad f S T := by
  have left : cell (fun x _ => x) S T = S := by ext i; simp [cell]
  have right : cell (fun _ y => y) S T = T := by ext i; simp [cell]
  have comp : cell (fun x _ => !x) S T = Sᶜ := by ext i; simp [cell]
  have inter : cell (fun x y => x && y) S T = S ∩ T := by ext i; simp [cell]
  have xor : cell (fun x y => x ^^ y) S T = S ∆ T := by
    ext i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [cell, hs, ht, mem_symmDiff]
  simp only [badCells, bad, left, right, comp, inter, xor]

/-- With k hits the right hand side is (k-1)². It dominates the
indicator of an error because k is an integer. -/
private theorem count_hits (g : Pattern → Bool) (C : Fin 4 → Pattern) :
    badPart g C ≤ 1 - (∑ i, bit (g (C i))) +
      ∑ i, ∑ j ∈ univ.erase i, bit (g (C i)) * bit (g (C j)) := by
  let h (i) := bit (g (C i))
  let k := (univ.filter fun i => g (C i)).card
  have hits : ∑ i, h i = (k : ℝ) := sum_boole _ _
  have row (i) : (∑ j ∈ univ.erase i, h i * h j) = h i * (k : ℝ) - h i := by
    have sq : h i * h i = h i := by simp [h, bit]
    rw [sum_erase_eq_sub (mem_univ i), ← mul_sum, hits, sq]
  change (if (∑ i, h i) = 1 then (0 : ℝ) else 1) ≤
    1 - (∑ i, h i) + ∑ i, ∑ j ∈ univ.erase i, h i * h j
  simp_rw [row, sum_sub_distrib, ← sum_mul, hits]
  by_cases zero : k = 0
  · simp [zero]
  by_cases one : k = 1
  · simp [one]
  have big : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  rw [if_neg (show (k : ℝ) ≠ 1 by exact_mod_cast one)]
  nlinarith

/-- Four lower bounds control missing hits. The twelve ordered pairs of
distinct parts control all multiple hits. -/
theorem part_error {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (pos : ∀ ω, 0 ≤ p ω)
    (g : Ω → Pattern → Bool) (target : Pattern → ℝ) (L D : ℝ)
    (low : ∀ c, target c - L ≤ ∑ ω, p ω * bit (g ω c))
    (collision : ∀ c d, apart c d →
      (∑ ω, p ω * bit (g ω c) * bit (g ω d)) ≤ D)
    (C : Fin 4 → Pattern) (hc : parts C) (total : (∑ i, target (C i)) = ∑ ω, p ω) :
    (∑ ω, p ω * badPart (g ω) C) ≤ 4*L + 12*D := by
  have first := sum_le_sum (s := univ) fun i _ => low (C i)
  rw [sum_sub_distrib, total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_comm (f := fun i ω => p ω * bit (g ω (C i)))] at first
  have second : (∑ ω, ∑ i, ∑ j ∈ univ.erase i, p ω * bit (g ω (C i)) * bit (g ω (C j))) ≤
      12*D := by
    rw [sum_comm]
    refine le_trans (b := ∑ i : Fin 4, ∑ _ ∈ univ.erase i, D) ?_ ?_
    · refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun j hj => collision _ _ (hc.2 i j (ne_of_mem_erase hj).symm)
    · simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
      linarith
  have h := sum_le_sum (s := univ) fun ω _ =>
    mul_le_mul_of_nonneg_left (count_hits (g ω) C) (pos ω)
  simp only [mul_add, mul_sub, mul_one, mul_sum, ← mul_assoc, sum_add_distrib,
    sum_sub_distrib] at h
  norm_num at first
  linarith only [h, first, second]

end Noncomputability.Sampling
end

/- Noncomputability.CellTests -/
section
/-! # From four-part counts to the membership tests -/
namespace Noncomputability.Sampling
open Finset

/-- Only lower bounds on the mean numbers of hits are needed. The
penalty for counting a position more than once is controlled by the
overlap bound for each ordered pair of disjoint sets. -/
theorem cell_tests {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (pos : ∀ ω, 0 ≤ p ω)
    (g : Ω → Pattern → Bool) (target : Pattern → ℝ) (L D : ℝ)
    (low : ∀ c, target c - L ≤ ∑ ω, p ω * bit (g ω c))
    (collision : ∀ c d, apart c d →
      (∑ ω, p ω * bit (g ω c) * bit (g ω d)) ≤ D)
    (total : ∀ C : Fin 4 → Pattern, parts C → (∑ i, target (C i)) = ∑ ω, p ω) :
    (∑ ω, p ω * badCells (g ω)) ≤ 20*L + 60*D := by
  obtain ⟨C,hc,h⟩ := five_partitions
  calc
    _ ≤ ∑ ω, p ω * ∑ k, badPart (g ω) (C k) :=
      sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h (g ω)) (pos ω)
    _ = ∑ k, ∑ ω, p ω * badPart (g ω) (C k) := by simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ _ : Fin 5, (4*L + 12*D) :=
      sum_le_sum fun k _ => part_error p pos g target L D low collision (C k) (hc k) (total _ (hc k))
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; norm_num; linarith

end Noncomputability.Sampling
end

/- Noncomputability.CellVolume -/
section
/-! # Hit volumes and pairwise intersections on unrevealed positions -/
namespace Noncomputability.Sampling
open Finset

variable {b n : ℕ} (q : Arrays b n → ℝ)

/-- Reindex by the three masks, the two arrays and the unrevealed position. -/
theorem trial_sum (h : CellTrial b n → ℝ) :
    (∑ r, trialMass q r * h r) =
      ∑ t : Frame n, ∑ z, q z * ((∑ i ∈ t.1ᶜ, h (t,z,i)) * b) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  rw [show t.1ᶜ = univ.filter (fun i => i ∉ t.1) by ext i; simp, sum_filter, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ t.1 <;> simp [trialMass, hi, mul_assoc, mul_comm]

private theorem bit_count (T : Masks n) (h : Fin n → Bool) :
    (∑ i ∈ T, bit (h i)) = ((T.filter fun i => h i).card : ℝ) := sum_boole _ _

variable (f : Masks n → Hit b n)

/-- A single hit counts exactly the corresponding symbol volume. -/
theorem cell_volume (c : Pattern) :
    (∑ r, trialMass q r * bit (trialHit f r c)) = ∑ t, volume q (found f c t) := by
  rw [trial_sum]
  simp only [trialHit, bit_count, volume, found, hits]

/-- Simultaneous hits count the common symbols only once. -/
theorem cell_intersection (c d : Pattern) :
    (∑ r, trialMass q r * bit (trialHit f r c) * bit (trialHit f r d)) =
      ∑ t, volume q (fun z => found f c t z ∩ found f d t z) := by
  simp_rw [mul_assoc]
  rw [trial_sum]
  have both (x y : Bool) : bit x * bit y = bit (x && y) := by
    cases x <;> cases y <;> simp [bit]
  have common (t : Frame n) (z : Arrays b n) :
      found f c t z ∩ found f d t z =
        t.1ᶜ.filter fun i => trialHit f (t,z,i) c && trialHit f (t,z,i) d := by
    ext i
    simp [found, hits, trialHit, and_assoc, and_left_comm]
  simp only [both, bit_count, volume, common]

end Noncomputability.Sampling
end

/- Noncomputability.CellMass -/
section
/-! # Total trial mass for a partition of the four cells -/
namespace Noncomputability.Sampling
open Finset

private theorem partition_size {n : ℕ} (C : Fin 4 → Pattern) (hc : parts C) (t : Frame n) :
    ∑ i, ((sample (C i) t).card : ℝ) = n := by
  have count (i) : ((sample (C i) t).card : ℝ) =
      ∑ j : Fin n, bit (C i (decide (j ∈ t.2.1)) (decide (j ∈ t.2.2))) :=
    (sum_boole _ _).symm
  simp_rw [count]
  rw [sum_comm]
  simp only [hc.1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- For each frame the four budgets sum to nb/2. Complementing the
revealed mask pairs frames whose combined trial mass is exactly nb. -/
theorem cell_mass {b n : ℕ} (q : Arrays b n → ℝ) (one : ∑ z, q z = 1)
    (C : Fin 4 → Pattern) (hc : parts C) :
    (∑ i, ∑ t : Frame n, budget b (C i) t) = ∑ r, trialMass q r := by
  let e : Equiv.Perm (Frame n) :=
    ⟨fun t => (t.1ᶜ,t.2), fun t => (t.1ᶜ,t.2), fun t => by simp, fun t => by simp⟩
  let m (t : Frame n) := ((t.1ᶜ.card : ℝ) * b)
  have total : (∑ r, trialMass q r) = ∑ t, m t := by
    have hv := trial_sum q (fun _ => 1)
    simp only [mul_one, sum_const, nsmul_eq_mul] at hv
    rw [hv]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_mul, one, one_mul]
  have pair (t : Frame n) : ∑ i, budget b (C i) t = (m t + m (e t)) / 2 := by
    unfold budget
    rw [← sum_div, ← sum_mul, partition_size C hc]
    change _ = ((t.1ᶜ.card : ℝ) * b + (t.1ᶜᶜ.card : ℝ) * b) / 2
    rw [← add_mul, ← Nat.cast_add, Finset.card_add_card_compl, Fintype.card_fin]
  rw [sum_comm, total]
  simp_rw [pair]
  rw [← sum_div, sum_add_distrib, Equiv.sum_comp e m, add_self_div_two]

end Noncomputability.Sampling
end

/- Noncomputability.TestSum -/
section
/-! # Counting the failed membership tests on the two fresh masks -/

namespace Noncomputability.Sampling
open Finset

/-- Remove the normalization for the independent pair of test masks.
The revealed mask remains summed on both sides. -/
theorem test_sum {b n : ℕ} (q : Arrays b n → ℝ) (f : Masks n → Hit b n) :
    (∑ r, trialMass q r * badCells (trialHit f r)) =
      (Fintype.card (Masks n) : ℝ)^2 * (∑ A, testCost q A (f A)) := by
  have pair (A : Masks n) (z : Arrays b n) (i : Fin n) :
      (∑ P : Masks n × Masks n, badCells (trialHit f ((A,P),z,i))) =
        errors (f A z i) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun S _ => sum_congr rfl fun T _ => cells_bad (f A z i) S T
  rw [trial_sum, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_comm, testCost, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  dsimp only
  rw [← mul_sum, ← sum_mul, sum_comm, mul_left_comm _ (q z)]
  refine congrArg (q z * ·) ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pair, mul_left_comm, mul_div_cancel₀ _ (by positivity), mul_comm]

end Noncomputability.Sampling
end

/- Noncomputability.GivenSlices -/
section
/-! # Estimating a subtuple and supplying missing coordinates -/

namespace Noncomputability.Sampling
open Control Survival Finset

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {b n : ℕ} (w : Ω → ℝ) (pos : ∀ ω, 0 ≤ w ω) (one : ∑ ω, w ω = 1)
    (X : Ω → Rows b n) (T A : Ω → Finset (Fin n)) (W : Ω → I) (Z : Ω → J)
    (more : ∀ u v, W u = W v → Z u = Z v)

include pos one more

/-- Send the desired set of indices before using a predictor for any
larger tuple. The larger set itself need not be supplied. -/
theorem given_slice (sub : ∀ u, T u ⊆ A u) :
    given w (fun u => retain (X u) (T u)) W ≤
      (n : ℝ) + given w (fun u => retain (X u) (A u)) Z := by
  let Y := fun u => retain (X u) (A u)
  have use := given_le w pos one (fun u => retain (X u) (T u)) W
    (fun u => (T u,Y u)) Z more (by
      intro u v _ eq
      obtain ⟨ht,hy⟩ := Prod.mk.inj eq
      rw [ht]
      exact retain_subset_eq _ _ _ _ _ (ht ▸ sub u) (sub v) hy)
  exact use.trans ((given_pair w pos one T Y Z).trans (add_le_add
    ((given_bits w pos one T Z).trans (mask_bits w pos one T)) le_rfl))

/-- If the requested set is known, augment an existing prediction with
a padded tuple giving just the missing entries. -/
theorem given_patch (known : ∀ u v, W u = W v → T u = T v) :
    given w (fun u => retain (X u) (T u)) W ≤
      given w (fun u => retain (X u) (A u)) Z +
        ((n : ℝ) + ∑ u, w u * (((T u \ A u).card : ℝ) * b)) := by
  let C := fun u => T u \ A u
  let Y := fun u => retain (X u) (A u)
  let D := fun u => retain (X u) (C u)
  have sub (u) : T u ⊆ A u ∪ C u := by
    intro i hi
    by_cases ha : i ∈ A u
    · exact mem_union_left _ ha
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,ha⟩)
  have use := given_le w pos one (fun u => retain (X u) (T u)) W
    (fun u => (Y u,D u)) Z more (by
      intro u v hw eq
      have ht := known u v hw
      have hy := retain_union_eq _ _ _ _ _ _ (Prod.mk.inj eq).1 (Prod.mk.inj eq).2
      rw [ht]
      exact retain_subset_eq _ _ _ _ _ (ht ▸ sub u) (sub v) hy)
  exact use.trans ((given_pair w pos one Y D Z).trans (add_le_add le_rfl
    ((given_bits w pos one D Z).trans (retain_bits w pos one X C))))

end Noncomputability.Sampling
end

/- Noncomputability.CommonPredictions -/
section
/-! # Width of a tuple recovered by two predictors -/

namespace Noncomputability.Sampling
open Control Survival Finset

/-- The tuple, the revealed part, and the remaining coordinates recover
the whole array. The two auxiliary masks cost at most n bits each. -/
theorem predicted_width {Ω : Type} [Fintype Ω] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ ω, 0 ≤ w ω) (one : ∑ ω, w ω = 1)
    (X : Ω → Rows b n) (A : Finset (Fin n)) (T : Ω → Finset (Fin n))
    (sub : ∀ ω, T ω ⊆ Aᶜ) :
    (∑ ω, w ω * ((T ω).card * (b : ℝ))) ≤ ((n : ℝ)*b - bits (law w X)) + 2*n +
      given w (fun ω => retain (X ω) (T ω)) (fun ω => retain (X ω) A) := by
  let C (ω) := (A ∪ T ω)ᶜ
  let W (ω) := retain (X ω) A
  let Y (ω) := retain (X ω) (T ω)
  let Z (ω) := retain (X ω) (C ω)
  have cover := cover_bits w pos one X (fun _ => A) T C W
    (fun ω => by rw [← union_assoc]; exact union_compl _) (fun _ _ e => e)
  have costs := (given_pair w pos one Y Z W).trans
    (add_le_add le_rfl ((given_bits w pos one Z W).trans (retain_bits w pos one X C)))
  have recover := cover.trans (add_le_add (retain_bits w pos one X (fun _ => A)) costs)
  have count (ω) : (A.card : ℝ) + (T ω).card + (C ω).card = n := by
    have disj : Disjoint A (T ω) := disjoint_left.mpr fun i hi ht => (mem_compl.mp (sub ω ht)) hi
    rw [← Nat.cast_add, ← Nat.cast_add, ← card_union_of_disjoint disj]
    unfold C
    rw [card_add_card_compl, Fintype.card_fin]
  have total : (∑ ω, w ω * (A.card * (b : ℝ))) +
      (∑ ω, w ω * ((T ω).card * (b : ℝ))) + (∑ ω, w ω * ((C ω).card * (b : ℝ))) =
        (n : ℝ) * b := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    simp only [← mul_add, ← add_mul, count, ← sum_mul, one, one_mul]
  linarith only [recover, total]

/-- Two predictions can cover the same unrevealed coordinates only to
the extent allowed by the array deficit, their conditional mutual
information and their two prediction errors. -/
theorem common_predictions {Ω I J : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {b n : ℕ}
    (w : Ω → ℝ) (pos : ∀ ω, 0 ≤ w ω) (one : ∑ ω, w ω = 1)
    (X : Ω → Rows b n) (A : Finset (Fin n)) (V : Ω → I) (U : Ω → J)
    (H G : Ω → Finset (Fin n)) (sub : ∀ ω, H ω ⊆ Aᶜ) :
    let W := fun ω => retain (X ω) A
    (∑ ω, w ω * (((H ω ∩ G ω).card : ℝ)*b)) ≤ ((n : ℝ)*b - bits (law w X)) + 4*n +
      (given w V W + given w U W - given w (fun ω => (V ω,U ω)) W) +
      given w (fun ω => retain (X ω) (H ω)) (fun ω => (W ω,V ω)) +
      given w (fun ω => retain (X ω) (G ω)) (fun ω => (W ω,U ω)) := by
  intro W
  let T (ω) := H ω ∩ G ω
  let Y (ω) := retain (X ω) (T ω)
  have width := predicted_width w pos one X A T (fun ω => inter_subset_left.trans (sub ω))
  have pair := two_predictors w pos one Y V U W
  have left := given_slice w pos one X T H (fun ω => (W ω,V ω)) (fun ω => (W ω,V ω))
    (fun _ _ h => h) (fun _ => inter_subset_left)
  have right := given_slice w pos one X T G (fun ω => (W ω,U ω)) (fun ω => (W ω,U ω))
    (fun _ _ h => h) (fun _ => inter_subset_right)
  linarith only [width, pair, left, right]

end Noncomputability.Sampling
end

/- Noncomputability.FoundOverlap -/
section
/-! # Overlap of hits from disjoint unions of cells -/

namespace Noncomputability.Sampling
open Control Finset

variable {b n : ℕ}

private theorem sample_or (c d : Pattern) (t : Frame n) :
    sample (fun x y => c x y || d x y) t = sample c t ∪ sample d t := by
  ext i
  simp [sample, cell]

private theorem budget_or (b : ℕ) (c d : Pattern) (hd : apart c d) (t : Frame n) :
    budget b (fun x y => c x y || d x y) t = budget b c t + budget b d t := by
  have disj : Disjoint (sample c t) (sample d t) := by
    refine disjoint_left.mpr fun i hc he => ?_
    exact hd _ _ (mem_filter.mp hc).2 (mem_filter.mp he).2
  unfold budget
  rw [sample_or, card_union_of_disjoint disj, Nat.cast_add, add_mul, add_div]

private theorem overlap_per_frame (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (f : Masks n → Hit b n) (L : ℝ) (hn : (n : ℝ) ≤ L)
    (dx : (n : ℝ)*b - bits (law q Prod.fst) ≤ L) (c d : Pattern) (t : Frame n) :
    volume q (fun z => found f c t z ∩ found f d t z) ≤
      5 * L + (observedCost q c t + observedCost q d t -
        observedCost q (fun x y => c x y || d x y) t) +
      foundCost q f c t + foundCost q f d t := by
  let W := fun z : Arrays b n => retain z.1 t.1
  let V := fun z : Arrays b n => retain z.2 (sample c t)
  let U := fun z : Arrays b n => retain z.2 (sample d t)
  have sup : observedCost q (fun x y => c x y || d x y) t ≤
      given q (fun z => (V z,U z)) W := by
    unfold observedCost
    rw [sample_or]
    exact given_le q pos one _ _ _ _ (fun _ _ h => h) fun _ _ _ h =>
      retain_union_eq _ _ _ _ _ _ (Prod.mk.inj h).1 (Prod.mk.inj h).2
  refine (common_predictions q pos one Prod.fst t.1 V U (found f c t) (found f d t)
    (fun z => filter_subset _ _)).trans ?_
  exact add_le_add (add_le_add (add_le_add (by linarith only [hn, dx])
    (sub_le_sub_left sup _)) le_rfl) le_rfl

/-- Averaging the two predictors costs at most three entropy errors,
one for each observed sample and one for the union. For disjoint
samples their three nominal budgets cancel exactly. -/
theorem found_overlap (q : Arrays b n → ℝ) (pos : ∀ z, 0 ≤ q z)
    (one : ∑ z, q z = 1) (f : Masks n → Hit b n) (L : ℝ) (hn : (n : ℝ) ≤ L)
    (dx : (n : ℝ)*b - bits (law q Prod.fst) ≤ L) (bounds : CellBounds q f L)
    (c d : Pattern) (hd : apart c d) :
    (∑ t, volume q (fun z => found f c t z ∩ found f d t z)) ≤
      10 * (Fintype.card (Frame n) * L) := by
  have left := (abs_le.mp (bounds.2 c).1).2
  have right := (abs_le.mp (bounds.2 d).1).2
  have both := (abs_le.mp (bounds.2 (fun x y => c x y || d x y)).1).1
  simp only [budget_or b c d hd, sum_add_distrib] at both
  refine (sum_le_sum (s := univ) (fun t _ =>
    overlap_per_frame q pos one f L hn dx c d t)).trans ?_
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  linarith only [left, right, both, (bounds.2 c).2.2, (bounds.2 d).2.2]

end Noncomputability.Sampling
end


