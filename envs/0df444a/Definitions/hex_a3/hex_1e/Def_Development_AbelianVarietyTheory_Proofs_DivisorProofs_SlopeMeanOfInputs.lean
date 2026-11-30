-- Prove2me | Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeMeanOfInputs
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeMeanOfInputs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:59:25.539335+00:00
-- url     : https://prove2.me/theorems/a31e8d43-62dc-4152-b53b-9cfd79bf677c
-- title:
--   Slope Mean Of Inputs
-- statement:
--   Definitions and structural lemmas for Slope Mean Of Inputs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SlopeMeanOfInputs.lean

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantDivisorBound
import Definitions.hex_4c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSmallnessOfDegreesStatement
import Definitions.hex_05.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallBoundOfPolySizeStatement
import Definitions.hex_8b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeOfAntisymmetricFamilyStatement
import Definitions.hex_f6.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeChangeOfRelabellingStatement
import Definitions.hex_06.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeFinalOfShapeChangeStatement
import Definitions.hex_10.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyChangeFormula
import Definitions.hex_38.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExactAsymptoticExistsStatement
import Definitions.hex_23.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundFromExactAsymptotic
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualVolumeAndSlopeMeanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
namespace GlobalTheory.Mean4
end GlobalTheory.Mean4


