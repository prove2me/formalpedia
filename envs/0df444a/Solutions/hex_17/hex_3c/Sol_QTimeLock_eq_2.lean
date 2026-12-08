-- Prove2me | solution 1 for QTimeLock.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:02:37.595759+00:00
-- url     : https://prove2.me/submissions/2032e8b1-0131-4e92-a294-4135905c9699

import Mathlib
import Definitions.hex_fc.hex_83.Def_QTimeLock_Basic

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open scoped Matrix ComplexOrder

namespace QTimeLock.Eq2

/-- `H^a` for a bit `a`. -/
noncomputable def hp (a : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  if a = 1 then hadamard else 1

/-- Single-qubit overlap `⟨u|H^a† H^{a'}|u'⟩`. -/
noncomputable def g (a a' u u' : ZMod 2) : ℂ :=
  ∑ b : ZMod 2, star (hp a b u) * hp a' b u'

theorem hi : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem sum_zmod2 (f : ZMod 2 → ℂ) : ∑ b : ZMod 2, f b = f 0 + f 1 := Fin.sum_univ_two f

theorem h01 : (0 : ZMod 2) ≠ 1 := by decide
theorem h10 : (1 : ZMod 2) ≠ 0 := by decide

theorem g_same (a u u' : ZMod 2) : g a a u u' = if u = u' then 1 else 0 := by
  have h := hi
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases u with rfl | rfl <;>
    rcases zmod2_cases u' with rfl | rfl <;>
    simp [g, hp, hadamard, sum_zmod2, Matrix.one_apply, h01, h10] <;>
    first | linear_combination 2 * h | linear_combination (0 : ℂ) * h

theorem g_diff (a a' u u' : ZMod 2) (h : a ≠ a') : ‖g a a' u u'‖ = (Real.sqrt 2)⁻¹ := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases a' with rfl | rfl <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases u' with rfl | rfl <;>
    simp [g, hp, hadamard, sum_zmod2, Matrix.one_apply, h01, h10] at h ⊢

theorem hadU_ket {n : ℕ} (c x : Fin n → ZMod 2) :
    hadU c *ᵥ ket x = fun y => ∏ i, hp (c i) (y i) (x i) := by
  ext y
  simp [Matrix.mulVec, dotProduct, ket, hadU, piKron, hp]

/-- The overlap factorizes over the qubits. -/
theorem braket_eq_prod {n : ℕ} (c c' x x' : Fin n → ZMod 2) :
    braket (hadU c *ᵥ ket x) (hadU c' *ᵥ ket x') = ∏ i, g (c i) (c' i) (x i) (x' i) := by
  rw [hadU_ket, hadU_ket]
  have h2 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (ZMod 2)))
    (fun i b => star (hp (c i) b (x i)) * hp (c' i) b (x' i))
  rw [Fintype.piFinset_univ] at h2
  simp only [g]
  rw [h2]
  simp only [braket, dotProduct, Pi.star_apply, star_prod, Finset.prod_mul_distrib]

theorem rpow_eq (t : ℕ) : (2 : ℝ) ^ (-(t : ℝ) / 2) = (Real.sqrt 2)⁻¹ ^ t := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; ring

theorem norm_le {n : ℕ} (c c' x x' : Fin n → ZMod 2) :
    ‖braket (hadU c *ᵥ ket x) (hadU c' *ᵥ ket x')‖ ≤ (2 : ℝ) ^ (-(hammingDist c c' : ℝ) / 2) := by
  rw [braket_eq_prod, norm_prod, rpow_eq]
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), ‖g (c i) (c' i) (x i) (x' i)‖ ≤
      if c i ≠ c' i then (Real.sqrt 2)⁻¹ else 1 := by
    intro i _
    by_cases h : c i = c' i
    · rw [h, g_same]; simp only [ne_eq, not_true_eq_false, if_false]
      split_ifs <;> simp
    · rw [g_diff _ _ _ _ h]; simp [h]
  refine (Finset.prod_le_prod (fun i _ => norm_nonneg _) hle).trans (le_of_eq ?_)
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

theorem orth {n : ℕ} (c x x' : Fin n → ZMod 2) (h : x ≠ x') :
    braket (hadU c *ᵥ ket x) (hadU c *ᵥ ket x') = 0 := by
  rw [braket_eq_prod]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [g_same, if_neg hi])

end QTimeLock.Eq2

open QTimeLock QTimeLock.Eq2 in
theorem solution {n k d : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : IsLinearCode C k d) :
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ x x' : Fin n → ZMod 2,
      ‖braket (hadU c *ᵥ ket x) (hadU c' *ᵥ ket x')‖ ≤ (2 : ℝ) ^ (-(hammingDist c c' : ℝ) / 2) ∧
      (2 : ℝ) ^ (-(hammingDist c c' : ℝ) / 2) ≤ (2 : ℝ) ^ (-(d : ℝ) / 2)) ∧
    (∀ c ∈ C, ∀ x x' : Fin n → ZMod 2, x ≠ x' →
      braket (hadU c *ᵥ ket x) (hadU c *ᵥ ket x') = 0) ∧
    (∀ c ∈ C, ∀ c' ∈ C, ∀ x x' : Fin n → ZMod 2, (c, x) ≠ (c', x') →
      ‖braket (hadU c *ᵥ ket x) (hadU c' *ᵥ ket x')‖ ≤ (2 : ℝ) ^ (-(d : ℝ) / 2)) := by
  have hmono : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      (2 : ℝ) ^ (-(hammingDist c c' : ℝ) / 2) ≤ (2 : ℝ) ^ (-(d : ℝ) / 2) := by
    intro c hc c' hc' hne
    have hd : (d : ℝ) ≤ hammingDist c c' := by exact_mod_cast hC.2 c hc c' hc' hne
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  refine ⟨fun c hc c' hc' hne x x' => ⟨norm_le c c' x x', hmono c hc c' hc' hne⟩,
    fun c _ x x' h => orth c x x' h, fun c hc c' hc' x x' hne => ?_⟩
  by_cases h : c = c'
  · subst h
    have hx : x ≠ x' := fun hx => hne (by rw [hx])
    rw [orth c x x' hx, norm_zero]
    positivity
  · exact (norm_le c c' x x').trans (hmono c hc c' hc' h)
