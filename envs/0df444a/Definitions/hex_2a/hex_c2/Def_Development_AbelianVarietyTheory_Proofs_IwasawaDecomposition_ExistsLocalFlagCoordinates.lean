-- Prove2me | Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalFlagCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalFlagCoordinates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:38:55.159502+00:00
-- url     : https://prove2.me/theorems/2ac2fb86-7d48-5f85-a5da-d5c339a6f9f9
-- title:
--   Exists Local Flag Coordinates
-- statement:
--   Definitions and structural lemmas for Exists Local Flag Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLocalFlagCoordinates.lean

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_23.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeFlag
import Definitions.hex_1a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalEquationComplexPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ShFam.FlagFrames
attribute [local instance] Over.cartesianMonoidalCategory
end GlobalTheory.ShFam.FlagFrames


