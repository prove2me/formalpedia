-- Prove2me | solution 1 for CortildKetels2026.thm_GD_tight
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:58:29.367596+00:00
-- url     : https://prove2.me/submissions/2b38cb6e-ff60-4f85-b7c8-1b0eb18f2661

import Definitions.hex_c6.hex_75.Def_CortildKetels2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

open scoped InnerProductSpace RealInnerProductSpace Gradient
open CortildKetels2026

namespace CortildKetels2026

theorem quad_grad (a t : ℝ) : ∇ (fun s : ℝ => a * s ^ 2) t = 2 * a * t := by
  rw [gradient_eq_deriv']
  exact (((hasDerivAt_pow 2 t).const_mul a).congr_deriv (by push_cast; ring)).deriv

theorem quad_iInf (a : ℝ) (ha : 0 ≤ a) : (⨅ s : ℝ, a * s ^ 2) = 0 := by
  apply le_antisymm
  · have := ciInf_le (f := fun s : ℝ => a * s ^ 2) ⟨0, by rintro _ ⟨s, rfl⟩; positivity⟩ 0
    simpa using this
  · exact le_ciInf fun s => by positivity

theorem quad_LSmooth (a L : ℝ) (ha : 0 ≤ a) (haL : 2 * a ≤ L) :
    LSmooth L (fun s : ℝ => a * s ^ 2) := by
  refine ⟨fun t => ((hasDerivAt_pow 2 t).const_mul a).differentiableAt, fun x y => ?_⟩
  rw [quad_grad, quad_grad, show 2 * a * x - 2 * a * y = (2 * a) * (x - y) by ring, norm_mul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right haL (norm_nonneg _)

theorem quad_PL (a μ : ℝ) (hμ : 0 < μ) (ha : μ ≤ 2 * a) :
    PLIneq μ (fun s : ℝ => a * s ^ 2) := by
  have ha0 : 0 ≤ a := by linarith
  refine ⟨⟨0, by rintro _ ⟨s, rfl⟩; positivity⟩, fun x => ?_⟩
  rw [quad_iInf a ha0, quad_grad, Real.norm_eq_abs, sq_abs, le_div_iff₀ (by positivity)]
  have : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith [mul_le_mul_of_nonneg_right ha (mul_nonneg ha0 this)]

theorem quad_iter (a γ x₀ : ℝ) (K : ℕ) :
    gdIter (fun s : ℝ => a * s ^ 2) (fun _ => γ) x₀ K = (1 - 2 * a * γ) ^ K * x₀ := by
  induction K with
  | zero => simp [gdIter]
  | succ k ih =>
    rw [gdIter, ih, quad_grad, smul_eq_mul]; ring

theorem thm_GD_tight_arch (L μ γ : ℝ) (hμ : 0 < μ) (hμL : μ < L) (hγ : 0 < γ)
    (hreg : γ * L ≤ 1 ∨ (2 - μ / L ≤ γ * L ∧ γ * L < 2)) :
    ∃ f : ℝ → ℝ, LSmooth L f ∧ PLIneq μ f ∧ ∃ x₀ : ℝ, 0 < f x₀ - (⨅ y, f y) ∧
      ∀ K : ℕ, f (gdIter f (fun _ => γ) x₀ K) - (⨅ y, f y) = gdRate L μ γ ^ K * (f x₀ - ⨅ y, f y) := by
  have hL : 0 < L := hμ.trans hμL
  have key : ∀ c : ℝ, 0 < c → μ ≤ c → c ≤ L → gdRate L μ γ = (1 - γ * c) ^ 2 →
      ∃ f : ℝ → ℝ, LSmooth L f ∧ PLIneq μ f ∧ ∃ x₀ : ℝ, 0 < f x₀ - (⨅ y, f y) ∧
        ∀ K : ℕ, f (gdIter f (fun _ => γ) x₀ K) - (⨅ y, f y) = gdRate L μ γ ^ K * (f x₀ - ⨅ y, f y) := by
    intro c hc hμc hcL hr
    refine ⟨fun s => c / 2 * s ^ 2, quad_LSmooth _ _ (by positivity) (by linarith),
      quad_PL _ _ hμ (by linarith), 1, ?_, fun K => ?_⟩
    · rw [quad_iInf _ (by positivity)]; simp; positivity
    · rw [quad_iInf _ (by positivity), quad_iter, hr, show (1:ℝ) - 2 * (c / 2) * γ = 1 - γ * c by ring]
      generalize 1 - γ * c = b
      ring
  rcases hreg with h | ⟨h1, h2⟩
  · exact key μ hμ le_rfl hμL.le (by unfold gdRate; rw [if_pos h])
  · apply key L hL hμL.le le_rfl
    have hr1 : 0 < μ / L := div_pos hμ hL
    have hr2 : μ / L < 1 := (div_lt_one hL).2 hμL
    have hgm : γ * μ = γ * L * (μ / L) := by field_simp
    unfold gdRate
    rw [if_neg (by linarith)]
    split_ifs with h3
    · have : γ * L = 2 - μ / L := le_antisymm h3 h1
      rw [hgm, this]; ring
    · ring

end CortildKetels2026

open scoped InnerProductSpace RealInnerProductSpace Gradient

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open CortildKetels2026 in
theorem solution (L μ γ : ℝ) (hμ : 0 < μ) (hμL : μ < L) (hγ : 0 < γ)
    (hreg : γ * L ≤ 1 ∨ (2 - μ / L ≤ γ * L ∧ γ * L < 2)) :
    ∃ f : ℝ → ℝ, LSmooth L f ∧ PLIneq μ f ∧ ∃ x₀ : ℝ, 0 < f x₀ - (⨅ y, f y) ∧
      ∀ K : ℕ, f (gdIter f (fun _ => γ) x₀ K) - (⨅ y, f y) = gdRate L μ γ ^ K * (f x₀ - ⨅ y, f y) := by
  apply CortildKetels2026.thm_GD_tight_arch <;> assumption
