-- Prove2me | solution 1 for Formalism.L2.SG.KappaOffDiagonal.irrVec_nohyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:29.165715+00:00
-- url     : https://prove2.me/submissions/d92aec79-7bac-4a45-aaf4-968a5e59a0d4

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_42.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovolumeSpans
import Theorems.hex_2e.hex_14.Thm_Formalism_L2_SG_KappaOffDiagonal_vector_eq_zero_of_orbital_zero
import Theorems.hex_a4.hex_08.Thm_Formalism_L2_SG_Closed_AvgCore_holds
import Theorems.hex_d6.hex_0d.Thm_Formalism_L2_SG_Closed_ChiTrivialC_holds
import Theorems.hex_93.hex_dc.Thm_Formalism_L2_SG_NonRelPf_nonRelCharC_holds
import Theorems.hex_9a.hex_b1.Thm_Formalism_L2_SG_Pf_ginfUnimod_holds
import Theorems.hex_eb.hex_b4.Thm_Formalism_L2_SG_Pf_nLamNinf_holds
import Theorems.hex_7e.hex_83.Thm_Formalism_L2_SG_Pf_psiInfChar_holds
import Theorems.hex_c2.hex_85.Thm_Formalism_L2_SG_Pf_rClosedC_holds
import Theorems.hex_6b.hex_86.Thm_Formalism_L2_SG_Pf_roDiscreteC_holds
import Theorems.hex_75.hex_0f.Thm_Formalism_L2_SG_TermOp_Vanish_ooVanish_of
import Theorems.hex_1b.hex_88.Thm_Formalism_L2_SG_TermOp_Vanish_rational_cocompact_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.KappaOffDiagonal
theorem _root_.solution {D : D7} {X : HidaSetting D} (Y : Full X) (u : D.what₂.Word) (t : GTu Y u) (ht : ¬ t.relevant) :
    (Y.tO u u).vec t = 0 :=
  vector_eq_zero_of_orbital_zero Y t
    (Vanish.ooVanish_of Formalism.L2.SG.Closed.AvgCore_holds Formalism.L2.SG.Pf.ginfUnimod_holds Formalism.L2.SG.Pf.nLamNinf_holds
      Formalism.L2.SG.Closed.ChiTrivialC_holds Formalism.L2.SG.Pf.psiInfChar_holds Formalism.L2.SG.Pf.rClosedC_holds
      Formalism.L2.SG.Pf.roDiscreteC_holds Formalism.L2.SG.TermOp.Vanish.rational_cocompact_holds Formalism.L2.SG.NonRelPf.nonRelCharC_holds Y t ht)
end Formalism.L2.SG.KappaOffDiagonal
