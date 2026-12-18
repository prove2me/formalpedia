-- Prove2me | Definitions.hex_ae.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapFlagDegreeIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapFlagDegreeIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:43:00.851605+00:00
-- url     : https://prove2.me/theorems/ae6ab362-c727-547b-bfac-4de1654e626c
-- title:
--   Swap Flag Degree Identity
-- statement:
--   Definitions and structural lemmas for Swap Flag Degree Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapFlagDegreeIdentity.lean

import Mathlib
import Definitions.hex_68.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricCombEquiv
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyGradedLinesIsometricStatement
import Definitions.hex_99.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericDegreeEqFlagDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
namespace GlobalTheory.CovTest.SwapZ
end GlobalTheory.CovTest.SwapZ


