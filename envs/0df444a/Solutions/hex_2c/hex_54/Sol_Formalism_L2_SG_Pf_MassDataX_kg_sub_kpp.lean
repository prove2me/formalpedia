-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MassDataX.kg_sub_kpp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:27:34.933299+00:00
-- url     : https://prove2.me/submissions/32ef55a9-9ccf-4315-ab30-382e0f232799

import Definitions.hex_9c.hex_17.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataPos
import Definitions.hex_c8.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXRed
import Definitions.hex_d1.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXLeaves
import Definitions.hex_5b.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_UnitaryGroupSecondCountableT2
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_70.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepSize
import Definitions.hex_c1.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxTop
import Definitions.hex_6c.hex_80.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXHaarPos
import Theorems.hex_f6.hex_59.Thm_Formalism_L2_SG_Pf_MassDataX_kg_sub_kv
import Theorems.hex_ee.hex_10.Thm_Formalism_L2_SG_Pf_MassDataX_stImA_holds
import Theorems.hex_dc.hex_63.Thm_Formalism_L2_SG_Pf_MassDataX_stK_holds
import Theorems.hex_e3.hex_4b.Thm_Formalism_L2_SG_Pf_MassDataX_stRed_holds
import Theorems.hex_d2.hex_56.Thm_MassDataIdxSteps_stK_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (p : TypX X)
namespace Formalism.L2.SG.Pf.MassDataX
theorem _root_.solution : MassDataIdxSteps.KgX X p ⊆ MassDataIdxSteps.KppX X hb p := by
  intro x hx
  obtain ⟨K, hK, -⟩ := stK_holds X p
  obtain ⟨ρ, hs, hρ⟩ := stRed_holds X p K hK
  obtain ⟨A, hA, hker, -⟩ := stImA_holds X hb p K hK ρ hs hρ
  have hxK : x ∈ (K : Set (MassDataIdxSteps.HAp X p)) := by
    rw [hK]
    exact kg_sub_kv X p hx
  rw [← hA]
  exact ⟨⟨x, hxK⟩, hker (MonoidHom.mem_ker.mpr ((hρ ⟨x, hxK⟩).mpr hx)), rfl⟩
end Formalism.L2.SG.Pf.MassDataX
