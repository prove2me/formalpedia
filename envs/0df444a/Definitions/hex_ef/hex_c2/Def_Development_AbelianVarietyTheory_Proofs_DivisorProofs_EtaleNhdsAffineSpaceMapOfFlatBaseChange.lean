-- Prove2me | Definitions.hex_ef.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNhdsAffineSpaceMapOfFlatBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNhdsAffineSpaceMapOfFlatBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:33:21.553755+00:00
-- url     : https://prove2.me/theorems/efc20bb8-36f4-5797-b8af-426ba2f4008a
-- title:
--   Etale Nhds Affine Space Map Of Flat Base Change
-- statement:
--   Definitions and structural lemmas for Etale Nhds Affine Space Map Of Flat Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleNhdsAffineSpaceMapOfFlatBaseChange.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.EtaleAtDescent
open TensorProduct
end GlobalTheory.EtaleAtDescent


