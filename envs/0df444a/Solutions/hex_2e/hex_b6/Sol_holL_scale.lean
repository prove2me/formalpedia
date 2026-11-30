-- Prove2me | solution 1 for holL_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:16.961546+00:00
-- url     : https://prove2.me/submissions/a6c29bef-dfdb-4bec-8bac-c8a4eac402c6

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_42.hex_b4.Thm_holW_scale
public import Theorems.hex_50.hex_64.Thm_jac_scale
public import Theorems.hex_6f.hex_23.Thm_holR_scale

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    holL (fun z => G ((s : ℂ) * z)) k r = (s : ℂ) • holL G k (s * r) := by
  have hint : (∫ θ in (0 : ℝ)..(2 * π), ((jac (fun z => G ((s : ℂ) * z)) r θ : ℝ) : ℂ) •
      (star (holW G k (s * r) θ) * projE0 * holW G k (s * r) θ)) =
      (s : ℂ) • ∫ θ in (0 : ℝ)..(2 * π), ((jac G (s * r) θ : ℝ) : ℂ) •
      (star (holW G k (s * r) θ) * projE0 * holW G k (s * r) θ) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [jac_scale hs0, ofReal_mul, smul_smul]
  simp only [holL, holH, holV, holQ, holW_scale, holR_scale k hG hs0 hs1 hr, hint,
    smul_mul_assoc, mul_smul_comm, smul_comm ((s : ℂ)) ((((k ^ 2 / 2 : ℝ)) : ℂ))]
