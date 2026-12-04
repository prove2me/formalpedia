-- Prove2me | solution 1 for KempeCloning.cloneState_normalized
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:31:17.497747+00:00
-- url     : https://prove2.me/submissions/726b150a-646c-4be8-9aa7-58b4bb0bc6ce

import Definitions.hex_2a.hex_53.Def_KempeCloning_cloneState
import Definitions.hex_b4.hex_49.Def_KempeCloning_normSq

namespace KempeCloning

open scoped Classical

/-- The Fock index of the `i`-th term of `|F_l⟩`. -/
def csIdx (m N l i : ℕ) : FockIndex := occ (m + l - i) i i (l - i) (N - l)

/-- The amplitude of the `i`-th term of `|F_l⟩`. -/
noncomputable def csCoeff (m l i : ℕ) : ℂ :=
  (((Real.sqrt ((m + l + 1).choose l : ℝ))⁻¹ : ℝ) : ℂ) *
    (((-1 : ℂ) ^ i) * ((Real.sqrt ((m + l - i).choose m : ℝ) : ℝ) : ℂ))

lemma csIdx_injective (m N l : ℕ) : Function.Injective (csIdx m N l) := by
  intro i j h
  have := congrFun h Mode.a2
  simpa [csIdx, occ] using this

lemma cloneState_eq_sum (m N l : ℕ) :
    cloneState m N l =
      ∑ i ∈ Finset.range (l + 1), Finsupp.single (csIdx m N l i) (csCoeff m l i) := by
  unfold cloneState
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rfl

lemma cloneState_apply_csIdx (m N l j : ℕ) (hj : j ≤ l) :
    cloneState m N l (csIdx m N l j) = csCoeff m l j := by
  rw [cloneState_eq_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [Finsupp.single_apply, if_neg]
    exact fun h => hij (csIdx_injective m N l h)
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) h

lemma cloneState_support_subset (m N l : ℕ) :
    (cloneState m N l).support ⊆ (Finset.range (l + 1)).image (csIdx m N l) := by
  rw [cloneState_eq_sum]
  refine (Finsupp.support_finsetSum).trans ?_
  intro n hn
  simp only [Finset.mem_biUnion] at hn
  obtain ⟨i, hi, hn⟩ := hn
  have := Finsupp.support_single_subset hn
  rw [Finset.mem_singleton] at this
  exact Finset.mem_image.2 ⟨i, hi, this.symm⟩

lemma norm_csCoeff_sq (m l i : ℕ) :
    ‖csCoeff m l i‖ ^ 2 = ((m + l - i).choose m : ℝ) / ((m + l + 1).choose l : ℝ) := by
  unfold csCoeff
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    sq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

/-- Weighted sums over the support of `|F_l⟩` reduce to sums over its `l + 1` terms. -/
lemma cloneState_weighted_sum (m N l : ℕ) (g : FockIndex → ℝ) :
    ∑ n ∈ (cloneState m N l).support, ‖cloneState m N l n‖ ^ 2 * g n =
      ∑ i ∈ Finset.range (l + 1),
        ((m + l - i).choose m : ℝ) / ((m + l + 1).choose l : ℝ) * g (csIdx m N l i) := by
  rw [Finset.sum_subset (cloneState_support_subset m N l)
      (fun n _ hn => by rw [Finsupp.notMem_support_iff.1 hn]; simp),
    Finset.sum_image (fun i _ j _ h => csIdx_injective m N l h)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [cloneState_apply_csIdx m N l i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)),
    norm_csCoeff_sq]

lemma sum_choose_reflect (m l : ℕ) :
    ∑ i ∈ Finset.range (l + 1), (m + l - i).choose m = (m + l + 1).choose l := by
  rw [← Finset.sum_range_reflect]
  have : ∀ i ∈ Finset.range (l + 1), (m + l - (l + 1 - 1 - i)).choose m = (m + i).choose m := by
    intro i hi
    have := Finset.mem_range.1 hi
    congr 1; omega
  rw [Finset.sum_congr rfl this]
  clear this
  induction l with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_symm_add,
      show m + (k + 1) + 1 = (m + (k + 1)) + 1 from rfl, Nat.choose_succ_succ']
    rfl

end KempeCloning

open KempeCloning Classical in
theorem solution (m N l : ℕ) (hl : l ≤ N) :
    KempeCloning.normSq (KempeCloning.cloneState m N l) = 1 ∧
      ∀ n ∈ (KempeCloning.cloneState m N l).support,
        n KempeCloning.Mode.a1 + n KempeCloning.Mode.a2 = m + l := by
  constructor
  · unfold normSq
    have h := cloneState_weighted_sum m N l (fun _ => 1)
    simp only [mul_one] at h
    rw [h, ← Finset.sum_div, ← Nat.cast_sum, sum_choose_reflect, div_self]
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (cloneState_support_subset m N l hn)
    have := Finset.mem_range.1 hi
    simp only [csIdx, occ]
    omega
