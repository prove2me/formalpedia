-- Prove2me | Definitions.hex_e9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsOpenFrames
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsOpenFrames
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:08:23.871775+00:00
-- url     : https://prove2.me/theorems/e95161f8-4b8c-547e-95ca-59d689c3554a
-- title:
--   Is Open Frames
-- statement:
--   Definitions and structural lemmas for Is Open Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/IsOpenFrames.lean

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical Topology
namespace GlobalTheory.SW.Neumann
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
def fac (la : Wt X.Ψ r) (x : Frame X.Ψ r) : ℝ :=
  ∏ τ, ∏ i : Fin r, ‖dmin X.Gm x τ i.succ / dmin X.Gm x τ i.castSucc‖ ^ (-(la τ i : ℝ) / 2)
omit [IsCMField E] in
theorem mapL_mul (γ δ : GL (Fin r) E) (L : Lt E r) : mapL (γ * δ) L = mapL γ (mapL δ L) := by
  unfold mapL
  rw [← Submodule.map_comp, Units.val_mul, Matrix.toLin'_mul]
  rfl
omit [IsCMField E] in
theorem mapL_one (L : Lt E r) : mapL (1 : GL (Fin r) E) L = L := by
  unfold mapL
  rw [Units.val_one, Matrix.toLin'_one]
  exact Submodule.map_id L
def mapE (γ : GL (Fin r) E) : Lt E r ≃ Lt E r where
  toFun := mapL γ
  invFun := mapL γ⁻¹
  left_inv L := by rw [← mapL_mul, inv_mul_cancel, mapL_one]
  right_inv L := by rw [← mapL_mul, mul_inv_cancel, mapL_one]
def op (𝓛 : Set (Lt E r)) (C : Lt E r → Lt E r → ℂ) (a : ℝ) (G : Lt E r → Frame X.Ψ r → ℂ)
    (L : Lt E r) (x : Frame X.Ψ r) : ℂ :=
  -(a : ℂ)⁻¹ * ∑' L' : {L' // L' ∈ 𝓛 ∧ L' ≠ L}, C L L'.1 * G L'.1 x
variable {X} {Δ : Subgroup (GL (Fin r) E)} {𝓛 : Set (Lt E r)} {μ : GL (Fin r) E → Lt E r → ℂ}
  {la : Wt X.Ψ r} {C : Lt E r → Lt E r → ℂ} {a θ : ℝ}
end
end GlobalTheory.SW.Neumann


