-- Prove2me | Definitions.hex_c7.hex_08.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsOpenComplexPointsAlgebra
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ExistsOpenComplexPointsAlgebra
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:36:51.42196+00:00
-- url     : https://prove2.me/theorems/c70876a8-03f8-5639-830c-8f8455c303d5
-- title:
--   Exists Open Complex Points Algebra
-- statement:
--   Definitions and structural lemmas for Exists Open Complex Points Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsOpenComplexPointsAlgebra.lean

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_33.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexPointsNonemptyDenseVariety
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
section
open GlobalTheory.Cartier GlobalTheory.CxPts ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
end


