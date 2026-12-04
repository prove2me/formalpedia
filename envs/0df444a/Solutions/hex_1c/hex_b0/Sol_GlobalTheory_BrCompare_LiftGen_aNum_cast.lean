-- Prove2me | solution 1 for GlobalTheory.BrCompare.LiftGen.aNum_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:33.589143+00:00
-- url     : https://prove2.me/submissions/a7d5aac3-c4d7-4059-bd4d-3dac6ad8390b

import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_31.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorsInDualWeylModule
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck GlobalTheory.BrCompare
open GlobalTheory GlobalTheory.BrCompare GlobalTheory.BrCompare.LiftGen
open GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators
variable {n : ℕ} {lam : DomWeight (n + 1)} {sg : DomWeight n}
namespace GlobalTheory.BrCompare.LiftGen
theorem _root_.solution (h : GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators.Interlace lam sg) (i : Fin n) :
    (aNum lam sg i : ℤ) = sg.w i - lam.w i.succ :=
  Int.toNat_of_nonneg (sub_nonneg.2 (h i).1)
end GlobalTheory.BrCompare.LiftGen
