-- Prove2me | solution 1 for LevelTowerAlt.proj_eig_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:36:09.83501+00:00
-- url     : https://prove2.me/submissions/c8b5a79b-971b-4c96-a464-bbeb33d25945

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_2c.hex_4b.Thm_LevelTowerAlt_proj_eig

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
variable {ρ}
namespace LevelTowerAlt
theorem _root_.solution {s t : 𝓞 E →+* ℂ} {x : W} (hx : x ∈ eigSp ρ s) (h : t ≠ s) : proj ρ t x = 0 := by
  rw [proj_eig hx, if_neg h]
end LevelTowerAlt
