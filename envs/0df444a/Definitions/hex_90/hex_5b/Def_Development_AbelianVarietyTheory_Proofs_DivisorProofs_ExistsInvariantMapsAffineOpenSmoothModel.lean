-- Prove2me | Definitions.hex_90.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantMapsAffineOpenSmoothModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantMapsAffineOpenSmoothModel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:48:18.446439+00:00
-- url     : https://prove2.me/theorems/905bbdf9-cf2f-523c-becd-62460111f886
-- title:
--   Exists Invariant Maps Affine Open Smooth Model
-- statement:
--   Definitions and structural lemmas for Exists Invariant Maps Affine Open Smooth Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvariantMapsAffineOpenSmoothModel.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_05.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenSmoothSchemeIsSpecSmoothAlgebraStatement
import Definitions.hex_d8.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningPreimageEqClosedImmersionPreimageStatement
import Definitions.hex_69.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningOpenImmersionPullbackSquareStatement
import Definitions.hex_02.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorProductSurjectiveKerOfAffinePullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum
end GlobalTheory.Mum


