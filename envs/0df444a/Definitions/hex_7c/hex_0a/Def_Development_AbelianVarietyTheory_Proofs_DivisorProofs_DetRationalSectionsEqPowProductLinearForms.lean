-- Prove2me | Definitions.hex_7c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetRationalSectionsEqPowProductLinearForms
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetRationalSectionsEqPowProductLinearForms
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T19:00:15.790269+00:00
-- url     : https://prove2.me/theorems/7c0a8cfc-4f04-52e9-bc51-f8a5add37589
-- title:
--   Det Rational Sections Eq Pow Product Linear Forms
-- statement:
--   Definitions and structural lemmas for Det Rational Sections Eq Pow Product Linear Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetRationalSectionsEqPowProductLinearForms.lean

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDeepestFiltrationStepEqRationalStatement
import Definitions.hex_bb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMultiplicationFlatColumnsEvalStatement
import Definitions.hex_47.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingMapDetFiltrationWithSymbolsStatement
import Definitions.hex_fe.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialCountsDegreeAndWeightedSumStatement
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymbolsOfEvaluatedColumnsHermitianMultSystemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HSShort
end GlobalTheory.HSShort


