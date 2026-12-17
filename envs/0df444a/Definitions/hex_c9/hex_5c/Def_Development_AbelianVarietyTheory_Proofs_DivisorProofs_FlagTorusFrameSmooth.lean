-- Prove2me | Definitions.hex_c9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameSmooth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagTorusFrameSmooth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:38:52.173823+00:00
-- url     : https://prove2.me/theorems/c95c17d7-ebcd-5a1c-8843-020e32505c62
-- title:
--   Flag Torus Frame Smooth
-- statement:
--   Definitions and structural lemmas for Flag Torus Frame Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagTorusFrameSmooth.lean

import Mathlib
import Definitions.hex_25.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerGeoHom
import Definitions.hex_8c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameWeylPermutationStatement
import Definitions.hex_3d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagComponentPointLiftValuationRing
import Definitions.hex_a0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriedFramesSpecialiseFlagComponentLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ShFam.Cell
end GlobalTheory.ShFam.Cell


