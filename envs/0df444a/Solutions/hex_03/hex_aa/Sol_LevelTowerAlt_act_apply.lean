-- Prove2me | solution 1 for LevelTowerAlt.act_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:14:48.125108+00:00
-- url     : https://prove2.me/submissions/0fe23587-dea9-4aab-864e-d542b05b2ef2

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_96.hex_d5.Thm_LevelTowerAlt_dec_spec
import Theorems.hex_c6.hex_fb.Thm_LevelTowerAlt_proj_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E]
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable (ρ : 𝓞 E →+* Module.End ℂ W)
namespace LevelTowerAlt
theorem _root_.solution (a : 𝓞 E) (x : W) : ρ a x = ∑ s : 𝓞 E →+* ℂ, s a • proj ρ s x := by
  have h0 := dec_spec (AddMonoidHom.mk' (fun b => ρ b x) (fun b c => by rw [map_add, LinearMap.add_apply])) a
  simpa only [AddMonoidHom.mk'_apply, proj_apply] using h0
end LevelTowerAlt
