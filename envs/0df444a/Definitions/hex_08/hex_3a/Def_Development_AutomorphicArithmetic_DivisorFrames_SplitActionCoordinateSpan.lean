-- Prove2me | Definitions.hex_08.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_SplitActionCoordinateSpan
-- name    : Development_AutomorphicArithmetic_DivisorFrames_SplitActionCoordinateSpan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:26:08.883522+00:00
-- url     : https://prove2.me/theorems/083a19e7-40a6-5c36-a70d-72cdd86ca7b6
-- title:
--   Split Action Coordinate Span
-- statement:
--   Definitions and structural lemmas for Split Action Coordinate Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SplitActionCoordinateSpan.lean

import Mathlib
import Definitions.hex_0d.hex_67.Def_Development_AutomorphicArithmetic_LocalEmbeddings_TriFrDefs
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.LineNorm GlobalTheory.Mean4O
attribute [local instance] Over.cartesianMonoidalCategory
section SlopeTestRemainingChoices
open Matrix TensorProduct
end SlopeTestRemainingChoices


