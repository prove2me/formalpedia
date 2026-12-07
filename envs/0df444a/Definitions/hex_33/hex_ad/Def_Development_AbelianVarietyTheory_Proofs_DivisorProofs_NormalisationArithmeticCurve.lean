-- Prove2me | Definitions.hex_33.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisationArithmeticCurve
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisationArithmeticCurve
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T18:48:30.877662+00:00
-- url     : https://prove2.me/theorems/33adf5c3-36d6-58ed-b93a-1b2f23efd111
-- title:
--   Normalisation Arithmetic Curve
-- statement:
--   Definitions and structural lemmas for Normalisation Arithmetic Curve, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisationArithmeticCurve.lean

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_ee.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonemptyNormalOpenArithmeticVarietyStatement
import Definitions.hex_95.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimensionOfDominantFlatCover
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_9d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteNormalFlatClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
namespace GlobalTheory.NormalCover
end GlobalTheory.NormalCover


