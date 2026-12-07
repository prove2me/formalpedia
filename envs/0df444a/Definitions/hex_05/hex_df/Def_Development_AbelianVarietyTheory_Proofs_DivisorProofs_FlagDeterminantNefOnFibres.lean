-- Prove2me | Definitions.hex_05.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDeterminantNefOnFibres
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDeterminantNefOnFibres
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T18:51:33.086172+00:00
-- url     : https://prove2.me/theorems/05df907f-cabc-5d82-973a-a2ccab485e2d
-- title:
--   Flag Determinant Nef On Fibres
-- statement:
--   Definitions and structural lemmas for Flag Determinant Nef On Fibres, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagDeterminantNefOnFibres.lean

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarHasHhUnique
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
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
open GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.Cartier
namespace GlobalTheory.FlagZ
end GlobalTheory.FlagZ


