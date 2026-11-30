-- Prove2me | solution 1 for GlobalTheory.Mean4.EqualCoeff.linRoot_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:40:37.297885+00:00
-- url     : https://prove2.me/submissions/14bd840e-9838-4f4b-88bb-ad4416da7adc

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_1a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualCoeffsOfSymmetric
import Definitions.hex_59.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeRenameInvariant
import Definitions.hex_ba.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeChangeOfRelabelling

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.EqualCoeff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [DecidableEq ι]
namespace GlobalTheory.Mean4.EqualCoeff
theorem _root_.solution (u : ι → Fin N → ℝ) : (linRoot u).IsHomogeneous 1 := by
  unfold linRoot
  exact (IsHomogeneous.sum _ _ _ fun x _ => (isHomogeneous_X _ _).C_mul _).neg
end GlobalTheory.Mean4.EqualCoeff
