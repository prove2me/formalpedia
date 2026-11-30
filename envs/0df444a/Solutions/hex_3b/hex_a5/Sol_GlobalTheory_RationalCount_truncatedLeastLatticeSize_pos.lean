-- Prove2me | solution 1 for GlobalTheory.RationalCount.truncatedLeastLatticeSize_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:45:18.436931+00:00
-- url     : https://prove2.me/submissions/f39fa33e-39a1-40d9-8a38-c4df5a8fe368

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_93.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FgOfHtNeZero
import Definitions.hex_d7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PackingGeometricMeanSeparated
import Definitions.hex_a1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPointStatement
import Definitions.hex_38.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizePos
import Theorems.hex_5d.hex_ee.Thm_GlobalTheory_RationalCount_lamX_ne_bot
import Theorems.hex_f1.hex_d5.Thm_GlobalTheory_NearLowerCompare_lamX_isLattice
import Theorems.hex_b8.hex_45.Thm_GlobalTheory_StepDualityCompare_lamX_ne_bot
import Theorems.hex_24.hex_96.Thm_GlobalTheory_StepDualityCompare_least_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.RationalCount
variable (I : AutInst)
namespace GlobalTheory.RationalCount
theorem _root_.solution (hn : 1 ≤ I.n) (x : I.GA) : 0 < tau1 I x :=
  lt_min (by norm_num) (GlobalTheory.StepDualityCompare.least_pos I x
    (GlobalTheory.NearLowerCompare.lamX_isLattice I x).fg (lamX_ne_bot I hn x))
end GlobalTheory.RationalCount
