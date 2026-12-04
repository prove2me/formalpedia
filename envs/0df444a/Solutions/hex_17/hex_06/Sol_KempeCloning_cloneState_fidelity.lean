-- Prove2me | solution 1 for KempeCloning.cloneState_fidelity
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:35:23.232743+00:00
-- url     : https://prove2.me/submissions/775876a8-592f-48fc-b8e9-69e8f2276f2b

import Definitions.hex_2a.hex_53.Def_KempeCloning_cloneState
import Definitions.hex_9d.hex_ef.Def_KempeCloning_relFreqA1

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

/-- `(m + 2) Σ_{i ≤ l} binom(m+l−i, m)(m+l−i) = binom(m+l+1, l)(m(m+2) + l(m+1))`. -/
lemma sum_choose_mul_reflect (m l : ℕ) :
    ((m : ℝ) + 2) * ∑ i ∈ Finset.range (l + 1),
        ((m + l - i).choose m : ℝ) * ((m + l - i : ℕ) : ℝ) =
      ((m + l + 1).choose l : ℝ) * ((m : ℝ) * (m + 2) + l * (m + 1)) := by
  rw [← Finset.sum_range_reflect]
  have : ∀ i ∈ Finset.range (l + 1),
      ((m + l - (l + 1 - 1 - i)).choose m : ℝ) * ((m + l - (l + 1 - 1 - i) : ℕ) : ℝ) =
        ((m + i).choose m : ℝ) * ((m + i : ℕ) : ℝ) := by
    intro i hi
    have := Finset.mem_range.1 hi
    rw [show m + l - (l + 1 - 1 - i) = m + i by omega]
  rw [Finset.sum_congr rfl this]
  clear this
  induction l with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 := Nat.add_one_mul_choose_eq (m + k + 1) k
    have h2 := Nat.choose_succ_right_eq (m + k + 1) k
    have h3 : (m + (k + 1)).choose m = (m + k + 1).choose (k + 1) := by
      rw [show m + (k + 1) = m + k + 1 by ring]
      exact Nat.choose_symm_of_eq_add (by ring)
    rw [show m + (k + 1) + 1 = m + k + 1 + 1 by ring, h3]
    rw [show m + k + 1 - k = m + 1 by omega] at h2
    have h1' : ((m : ℝ) + k + 1 + 1) * ((m + k + 1).choose k : ℝ) =
        ((m + k + 1 + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast h1
    have h2' : ((m + k + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        ((m + k + 1).choose k : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast h2
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    push_cast
    apply mul_right_cancel₀ hk.ne'
    linear_combination ((m : ℝ) * (m + 2) + ((k : ℝ) + 1) * (m + 1)) * h1' +
      ((m : ℝ) + 2) * ((m : ℝ) + k + 1) * h2'

end KempeCloning

open KempeCloning Classical in
theorem solution (m N l : ℕ) (hl : l ≤ N) (hml : 0 < m + l) :
    KempeCloning.relFreqA1 (KempeCloning.cloneState m N l) =
        ((m + l + 1).choose l : ℝ)⁻¹ *
          ∑ i ∈ Finset.range (l + 1),
            ((m + l - i).choose m : ℝ) * (((m + l - i : ℕ) : ℝ) / ((m : ℝ) + l)) ∧
      KempeCloning.relFreqA1 (KempeCloning.cloneState m N l) =
        ((m : ℝ) * (m + 2) + l * (m + 1)) / (((m : ℝ) + l) * (m + 2)) := by
  have hrel : relFreqA1 (cloneState m N l) =
      ((m + l + 1).choose l : ℝ)⁻¹ *
          ∑ i ∈ Finset.range (l + 1),
            ((m + l - i).choose m : ℝ) * (((m + l - i : ℕ) : ℝ) / ((m : ℝ) + l)) := by
    unfold relFreqA1
    rw [cloneState_weighted_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hsum : ((m + l - i : ℕ) : ℝ) + (i : ℝ) = (m : ℝ) + l := by
      rw [← Nat.cast_add, show m + l - i + i = m + l by omega]; push_cast; ring
    simp only [csIdx, occ]
    rw [hsum]; ring
  refine ⟨hrel, ?_⟩
  rw [hrel]
  have hpos : (0 : ℝ) < (m : ℝ) + l := by exact_mod_cast hml
  have hC : (0 : ℝ) < ((m + l + 1).choose l : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have key := sum_choose_mul_reflect m l
  rw [eq_div_iff (by positivity)]
  simp_rw [mul_div_assoc']
  rw [← Finset.sum_div]
  field_simp
  linear_combination key
