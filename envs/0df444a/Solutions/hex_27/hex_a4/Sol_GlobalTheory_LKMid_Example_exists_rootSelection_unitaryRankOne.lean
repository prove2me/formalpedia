-- Prove2me | solution 1 for GlobalTheory.LKMid.Example.exists_rootSelection_unitaryRankOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:59:40.321705+00:00
-- url     : https://prove2.me/submissions/817f90c9-885f-479c-8f28-3f7b46f7099a

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_f7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwOrbMEqTwOrbUOfNormal
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Theorems.hex_2a.hex_a3.Thm_GlobalTheory_LKMid_exists_isSel_of_isSimple
import Theorems.hex_1b.hex_93.Thm_GlobalTheory_LKMid_Example_isSimple_unitaryRankOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid
open GlobalTheory.LKMid.Example
open GlobalTheory.LKTrip.Example
namespace GlobalTheory.LKMid.Example
theorem _root_.solution : ∃ sel, IsSel (ex 1 one_ne_zero) sel := exists_isSel_of_isSimple _ isSimple_unitaryRankOne
end GlobalTheory.LKMid.Example
