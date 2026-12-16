-- Prove2me | Definitions.hex_72.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexPointStalkFrameVectorsEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexPointStalkFrameVectorsEqStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:57:28.135481+00:00
-- url     : https://prove2.me/theorems/72cf0475-9399-502c-843d-b3431a77ea1b
-- title:
--   Complex Point Stalk Frame Vectors Eq Statement
-- statement:
--   Definitions and structural lemmas for Complex Point Stalk Frame Vectors Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ComplexPointStalkFrameVectorsEqStatement.lean

import Mathlib
import Definitions.hex_8c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexPointStalkFrameVectorsEq
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_84.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfConjEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.LieBase
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts
open scoped Topology
open ReciprocityTheory.L2DbarEstimates (V)


