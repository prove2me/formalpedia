-- Prove2me | solution 1 for hasDerivAt_picardSol
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:53:33.542116+00:00
-- url     : https://prove2.me/submissions/2b1e28fe-c87d-4362-8bad-daaaf2e4a01b

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_c9.hex_0a.Thm_continuous_picardSol
public import Theorems.hex_a8.hex_b0.Thm_picardSol_eq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable [CompleteSpace 𝔸]
theorem _root_.solution {C : ℝ → 𝔸} (hC : Continuous C) {M : ℝ} (hM : ∀ t, ‖C t‖ ≤ M)
    (t : ℝ) : HasDerivAt (picardSol C) (C t * picardSol C t) t := by
  have hfun : picardSol C = fun t => 1 + ∫ s in (0 : ℝ)..t, C s * picardSol C s :=
    funext (picardSol_eq hC hM)
  have hc : Continuous fun s => C s * picardSol C s := hC.mul (continuous_picardSol hC hM)
  have h := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add 1
  rwa [← hfun] at h
