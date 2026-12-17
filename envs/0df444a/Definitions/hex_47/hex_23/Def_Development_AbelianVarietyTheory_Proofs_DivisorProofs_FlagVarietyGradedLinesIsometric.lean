-- Prove2me | Definitions.hex_47.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyGradedLinesIsometric
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyGradedLinesIsometric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:48:29.437694+00:00
-- url     : https://prove2.me/theorems/47233c49-2e30-5967-87e4-6af40bb9a64b
-- title:
--   Flag Variety Graded Lines Isometric
-- statement:
--   Definitions and structural lemmas for Flag Variety Graded Lines Isometric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagVarietyGradedLinesIsometric.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSec
import Definitions.hex_78.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalFlagExistsStatement
import Definitions.hex_0c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalFlagUniversalStatement
import Definitions.hex_8e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalFlagMapUniqueStatement
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalFlagGradedIsometricStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
namespace GlobalTheory.FlagZ.Taut
end GlobalTheory.FlagZ.Taut


