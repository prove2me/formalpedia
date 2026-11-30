-- Prove2me | solution 1 for cf_tail_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:10:06.771409+00:00
-- url     : https://prove2.me/submissions/0315916b-7739-4ea0-8286-d5c64a5823c2

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_9f.hex_8e.Thm_hasSum_sq_cf
public import Theorems.hex_4b.hex_fc.Thm_cf_deriv
public import Theorems.hex_33.hex_80.Thm_tsum_sq_cf_le
public import Theorems.hex_bd.hex_a1.Thm_summable_int_tail
public import Theorems.hex_2b.hex_37.Thm_am_gm_aux

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {f f' : ℝ → ℂ} (hf : ∀ θ, HasDerivAt f (f' θ) θ) (hf' : Continuous f')
    (hper : f (2 * π) = f 0) {B : ℝ} (hB : ∀ θ, ‖f' θ‖ ≤ B) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℤ => if N < m.natAbs then ‖cf f m‖ else 0) ∧
      ∑' m : ℤ, (if N < m.natAbs then ‖cf f m‖ else 0) ≤
        t * B ^ 2 / 2 + (∑' m : ℤ, if N < m.natAbs then 1 / (m : ℝ) ^ 2 else 0) / (2 * t) := by
  have hsq : Summable fun m => ‖cf f' m‖ ^ 2 := (hasSum_sq_cf hf').summable
  set g : ℤ → ℝ := fun m => t / 2 * ‖cf f' m‖ ^ 2 +
    (if N < m.natAbs then 1 / (m : ℝ) ^ 2 else 0) / (2 * t) with hg
  have hgs : Summable g := (hsq.mul_left _).add ((summable_int_tail N).div_const _)
  have hle : ∀ m : ℤ, (if N < m.natAbs then ‖cf f m‖ else 0) ≤ g m := by
    intro m
    split_ifs with hm
    · have hm0 : m ≠ 0 := by omega
      have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
      have hcf : ‖cf f m‖ = ‖cf f' m‖ * (1 / |(m : ℝ)|) := by
        rw [cf_deriv hf hf' hper m, norm_mul, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_intCast]
        field_simp
      rw [hcf, hg]
      have := am_gm_aux (x := ‖cf f' m‖) (y := 1 / |(m : ℝ)|) ht
      have e : (1 / |(m : ℝ)|) ^ 2 = 1 / (m : ℝ) ^ 2 := by rw [div_pow, sq_abs, one_pow]
      rw [e] at this
      simp only [hm, if_true]
      calc ‖cf f' m‖ * (1 / |(m : ℝ)|) ≤ (t * ‖cf f' m‖ ^ 2 + 1 / (m : ℝ) ^ 2 / t) / 2 := this
        _ = t / 2 * ‖cf f' m‖ ^ 2 + 1 / (m : ℝ) ^ 2 / (2 * t) := by field_simp
    · rw [hg]; simp only [hm, if_false, zero_div, add_zero]; positivity
  have hnn : ∀ m : ℤ, 0 ≤ (if N < m.natAbs then ‖cf f m‖ else 0) := fun m => by
    split_ifs <;> positivity
  have hS : Summable (fun m : ℤ => if N < m.natAbs then ‖cf f m‖ else 0) :=
    hgs.of_nonneg_of_le hnn hle
  refine ⟨hS, (hS.tsum_le_tsum hle hgs).trans ?_⟩
  rw [hg, (hsq.mul_left _).tsum_add ((summable_int_tail N).div_const _), tsum_mul_left,
    tsum_div_const]
  have := tsum_sq_cf_le hf' hB
  have : t / 2 * ∑' m, ‖cf f' m‖ ^ 2 ≤ t / 2 * B ^ 2 := by gcongr
  linarith
