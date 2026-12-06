-- Prove2me | Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverComparisonScalarEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverComparisonScalarEqOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:11:39.892322+00:00
-- url     : https://prove2.me/theorems/0bd0d056-1f15-5871-9b31-f596896c4c49
-- title:
--   Cover Comparison Scalar Eq One
-- statement:
--   Definitions and structural lemmas for Cover Comparison Scalar Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverComparisonScalarEqOne.lean

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_96.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelComponentsDoubleCosetsCongruenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
namespace GlobalTheory.LevScalar
open scoped Matrix
section Alg
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
end Alg
end GlobalTheory.LevScalar


