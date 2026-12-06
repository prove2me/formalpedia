-- Prove2me | solution 1 for Cmp6.ainfMap_gOC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:25:51.161959+00:00
-- url     : https://prove2.me/submissions/f6328461-5420-43e1-bc64-f2b8f05a8861

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_53.hex_fe.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_AinfAlgebraMaps_CAAlgebraMapGOC
import Theorems.hex_ec.hex_8e.Thm_Cmp6_tiltMap_gOC
import Theorems.hex_10.hex_42.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_coeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Formalism.BasicNotions.Loc (GQ)
open Cmp6
variable (l : ℕ) [Fact l.Prime]
namespace Cmp6
theorem _root_.solution (g : GQ l) (a : Reformulated.AutPerF.Ainf l (OC l)) :
    Formalism.Per6.ainfMap l (Reformulated.AutPerF.Ainf.map l (gOC l g) a) =
      Formalism.Per6.toBot g • Formalism.Per6.ainfMap l a := by
  rw [Reformulated.AutPerF.Ainf.map, tiltMap_gOC]
  refine WittVector.ext fun n => ?_
  rw [AInf.gal_smul_coeff]
  exact PositivityTheory.LocInh.tiltMap_tiltInv l _
end Cmp6
