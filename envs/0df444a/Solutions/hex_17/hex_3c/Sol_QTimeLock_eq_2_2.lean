-- Prove2me | solution 2 for QTimeLock.eq_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:07:17.675583+00:00
-- url     : https://prove2.me/submissions/afb58bd7-a128-4818-87c7-dc084a6809ba

import Mathlib
import Definitions.hex_fc.hex_83.Def_QTimeLock_Basic

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace Sol
open QTimeLock

/-- single-qubit gate `H^a`. -/
noncomputable def gate (a : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  if a = 1 then hadamard else 1

/-- one-coordinate overlap. -/
noncomputable def F (a a' y y' : ZMod 2) : ℂ :=
  ∑ b : ZMod 2, (starRingEnd ℂ) (gate a b y) * gate a' b y'

lemma z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma sum2 (f : ZMod 2 → ℂ) : ∑ b : ZMod 2, f b = f 0 + f 1 := by
  have : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [this, Finset.sum_pair (by decide)]

lemma s2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma s2ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h; have := s2; rw [h] at this; norm_num at this

lemma F_same (a y y' : ZMod 2) : F a a y y' = if y = y' then 1 else 0 := by
  have h2 := s2
  have hne := s2ne
  unfold F
  rw [sum2]
  rcases z2 a with rfl | rfl <;> rcases z2 y with rfl | rfl <;> rcases z2 y' with rfl | rfl <;>
    simp [gate, hadamard] <;> field_simp <;> first | (rw [sq, h2]; norm_num) | ring

lemma F_diff (a a' y y' : ZMod 2) (h : a ≠ a') : ‖F a a' y y'‖ = (Real.sqrt 2)⁻¹ := by
  have hn : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  unfold F
  rw [sum2]
  rcases z2 a with rfl | rfl <;> rcases z2 a' with rfl | rfl <;> first | exact absurd rfl h | skip
  all_goals
    rcases z2 y with rfl | rfl <;> rcases z2 y' with rfl | rfl <;>
      simp [gate, hadamard]

lemma col_apply {n : ℕ} (c x z : Fin n → ZMod 2) :
    (hadU c *ᵥ ket x) z = ∏ i, gate (c i) (z i) (x i) := by
  have : (hadU c *ᵥ ket x) z = hadU c z x := by
    simp [Matrix.mulVec, dotProduct, ket]
  rw [this]
  simp only [hadU, piKron, Matrix.of_apply, gate]

lemma braket_eq {n : ℕ} (c c' x x' : Fin n → ZMod 2) :
    braket (hadU c *ᵥ ket x) (hadU c' *ᵥ ket x') = ∏ i, F (c i) (c' i) (x i) (x' i) := by
  unfold braket F
  rw [Fintype.prod_sum]
  simp only [dotProduct, Pi.star_apply, col_apply, RCLike.star_def, map_prod,
    Finset.prod_mul_distrib]

lemma inv_sqrt_pow (k : ℕ) : ((Real.sqrt 2)⁻¹) ^ k = (2 : ℝ) ^ (-(k : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  congr 1; ring

lemma norm_le {n : ℕ} (c c' x x' : Fin n → ZMod 2) :
    ‖braket (hadU c *ᵥ ket x) (hadU c' *ᵥ ket x')‖ ≤
      (2 : ℝ) ^ (-(hammingDist c c' : ℝ) / 2) := by
  rw [braket_eq, norm_prod, ← inv_sqrt_pow]
  have h1 : ∀ i, ‖F (c i) (c' i) (x i) (x' i)‖ ≤
      (if c i ≠ c' i then (Real.sqrt 2)⁻¹ else 1) := by
    intro i
    by_cases h : c i = c' i
    · rw [if_neg (not_not.2 h), h, F_same]
      split_ifs <;> simp
    · rw [if_pos h, F_diff _ _ _ _ h]
  calc ∏ i, ‖F (c i) (c' i) (x i) (x' i)‖
      ≤ ∏ i, (if c i ≠ c' i then (Real.sqrt 2)⁻¹ else 1) :=
        Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => h1 i)
    _ = ((Real.sqrt 2)⁻¹) ^ hammingDist c c' := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        rfl

lemma same_zero {n : ℕ} (c x x' : Fin n → ZMod 2) (h : x ≠ x') :
    braket (hadU c *ᵥ ket x) (hadU c *ᵥ ket x') = 0 := by
  rw [braket_eq]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [F_same, if_neg hi]

end Sol

open QTimeLock in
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
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (d : ℝ) ≤ hammingDist c c' := by exact_mod_cast hC.2 c hc c' hc' hne
    linarith
  refine ⟨fun c hc c' hc' hne x x' => ⟨Sol.norm_le c c' x x', hmono c hc c' hc' hne⟩,
    fun c _ x x' h => Sol.same_zero c x x' h, ?_⟩
  intro c hc c' hc' x x' hne
  by_cases h : c = c'
  · subst h
    have hx : x ≠ x' := fun hx => hne (by rw [hx])
    rw [Sol.same_zero c x x' hx, norm_zero]
    positivity
  · exact (Sol.norm_le c c' x x').trans (hmono c hc c' hc' h)
