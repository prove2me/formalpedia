-- Prove2me | solution 1 for CompanionTheory.Rg.FlSep.stSepDefB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:30:59.410282+00:00
-- url     : https://prove2.me/submissions/9c34ddbe-23d3-47a6-a1ba-949b7908a855

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_3e.hex_b2.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_ArchimedeanDenseStabilizers_DenseRangeOfNotIsReal
import Definitions.hex_03.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalHeightBasePairEqModuleProduct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_7d.hex_a2.Def_Formalism_LocalToGlobal_IndefiniteReal_CoreTExist
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_a2.hex_50.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_ArchimedeanDenseStabilizers_StabOfMemLevelOpen
import Theorems.hex_c5.hex_96.Thm_CompanionTheory_Rg_FlSep_isSep_of_posDef
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open scoped TensorProduct Matrix Pointwise
noncomputable section
namespace CompanionTheory.Rg.FlSep
theorem _root_.solution : CompanionTheory.Rg.Fl.StSepDef := by
  intro F E _ _ _ _ _ σ h n J hJ hp v K hKo hKc
  exact CompanionTheory.Rg.FlSep.isSep_of_posDef h hJ hp v K hKo hKc
end CompanionTheory.Rg.FlSep
