-- Prove2me | solution 1 for LevelTowerAlt.proj_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:25:24.32581+00:00
-- url     : https://prove2.me/submissions/bc6c1833-e3bf-457a-960f-5d0def7d7660

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_72.hex_0a.Thm_P2M_LevelTowerAlt_emb_uniq__0ca2cfa9a935
import Theorems.hex_8a.hex_d5.Thm_LevelTowerAlt_mem_eig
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
variable {ρ}
open Classical
namespace LevelTowerAlt
theorem _root_.solution {s : 𝓞 E →+* ℂ} {x : W} (hx : x ∈ eigSp ρ s) (t : 𝓞 E →+* ℂ) :
    proj ρ t x = if t = s then x else 0 := by
  refine emb_uniq₂ (w := fun t => proj ρ t x) (w' := fun t => if t = s then x else 0) (fun a => ?_) t
  rw [← act_apply, mem_eig.1 hx a]
  simp
end LevelTowerAlt
