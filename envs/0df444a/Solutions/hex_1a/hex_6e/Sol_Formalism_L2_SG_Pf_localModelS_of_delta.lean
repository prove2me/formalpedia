-- Prove2me | solution 1 for Formalism.L2.SG.Pf.localModelS_of_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:49:16.308409+00:00
-- url     : https://prove2.me/submissions/f0ccb636-ef7c-450f-a1ca-800ceb580878

import Mathlib
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKSN
import Theorems.hex_bd.hex_c1.Thm_Formalism_L2_SG_Pf_LMK_modNorm_of
import Theorems.hex_bd.hex_01.Thm_Formalism_L2_SG_Pf_localModelS_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : Formalism.BasicNotions.D7} (hDP : LMK.DeltaProd D) : Formalism.L2.SG.DataCut.LocalModelS D := by
  first
  | exact localModelS_of (LMK.modNorm_of hDP)
  | exact Formalism.L2.SG.Pf.localModelS_of (LMK.modNorm_of hDP)
  | exact Formalism.L2.SG.localModelS_of (LMK.modNorm_of hDP)
  | exact Formalism.L2.SG.DataCut.localModelS_of (LMK.modNorm_of hDP)
end Formalism.L2.SG.Pf
