-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.diffProd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:00:31.514736+00:00
-- url     : https://prove2.me/submissions/dc46d0d4-f4da-4ce6-8956-1479d480baa9

import Mathlib
import Definitions.hex_48.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiffProd
import Definitions.hex_c4.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValDiffProd
import Theorems.hex_d6.hex_b5.Thm_Formalism_L2_SG_Pf_NcVal_hasProd_absV_dV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.LocVol Formalism.L2.SG.MassDataConc Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcVal
theorem _root_.solution : DiffProd X := by
  exact hasProd_absV_dV _
end Formalism.L2.SG.Pf.NcVal
