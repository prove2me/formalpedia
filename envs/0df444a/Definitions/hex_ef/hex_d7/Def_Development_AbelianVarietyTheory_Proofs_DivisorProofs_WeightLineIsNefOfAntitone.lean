-- Prove2me | Definitions.hex_ef.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineIsNefOfAntitone
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineIsNefOfAntitone
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:59:48.410428+00:00
-- url     : https://prove2.me/theorems/efd7b343-472a-5b5c-863f-e419cbaf8314
-- title:
--   Weight Line Is Nef Of Antitone
-- statement:
--   Definitions and structural lemmas for Weight Line Is Nef Of Antitone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightLineIsNefOfAntitone.lean

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarHasHhUnique
import Definitions.hex_0a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelExpNonneg
import Definitions.hex_32.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveOfIsometricStatement
import Definitions.hex_b1.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveNonnegCombinationStatement
import Definitions.hex_96.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHeightTensorAdditiveOnCurvesStatement
import Definitions.hex_60.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDeterminantNefOnFibresStatement
import Definitions.hex_9f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDeterminantNonnegCurveDegreeStatement
import Definitions.hex_96.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDeterminantEndpointsTrivialStatement
import Definitions.hex_8f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineClassFlagDeterminantExpansionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CovTop GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.Cartier
noncomputable section
namespace GlobalTheory.FlagZ.WtNef
end GlobalTheory.FlagZ.WtNef


