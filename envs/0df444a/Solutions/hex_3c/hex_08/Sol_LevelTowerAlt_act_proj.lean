-- Prove2me | solution 1 for LevelTowerAlt.act_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:25:22.151934+00:00
-- url     : https://prove2.me/submissions/cfea2a3a-4874-461a-96d4-17b98e300109

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_72.hex_0a.Thm_P2M_LevelTowerAlt_emb_uniq__0ca2cfa9a935
import Theorems.hex_03.hex_aa.Thm_LevelTowerAlt_act_apply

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
theorem _root_.solution (s : 𝓞 E →+* ℂ) (a : 𝓞 E) (x : W) : ρ a (proj ρ s x) = s a • proj ρ s x := by
  refine emb_uniq₂ (w := fun t => ρ a (proj ρ t x)) (w' := fun t => t a • proj ρ t x) (fun c => ?_) s
  calc ∑ t : 𝓞 E →+* ℂ, t c • ρ a (proj ρ t x) = ρ a (∑ t : 𝓞 E →+* ℂ, t c • proj ρ t x) := by
        simp [map_sum, map_smul]
    _ = ρ (c * a) x := by
        rw [← act_apply, mul_comm, map_mul]
        rfl
    _ = ∑ t : 𝓞 E →+* ℂ, t c • t a • proj ρ t x := by
        rw [act_apply]
        exact Finset.sum_congr rfl fun t _ => by rw [map_mul, mul_smul]
end LevelTowerAlt
