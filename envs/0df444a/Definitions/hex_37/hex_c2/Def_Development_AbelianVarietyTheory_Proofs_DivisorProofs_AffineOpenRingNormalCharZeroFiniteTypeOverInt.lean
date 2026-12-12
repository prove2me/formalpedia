-- Prove2me | Definitions.hex_37.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenRingNormalCharZeroFiniteTypeOverInt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineOpenRingNormalCharZeroFiniteTypeOverInt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:11:56.069153+00:00
-- url     : https://prove2.me/theorems/37c260c3-c2e6-5437-9c41-821efd3feda0
-- title:
--   Affine Open Ring Normal Char Zero Finite Type Over Int
-- statement:
--   Definitions and structural lemmas for Affine Open Ring Normal Char Zero Finite Type Over Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineOpenRingNormalCharZeroFiniteTypeOverInt.lean

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_2c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapGermFromSpec
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace GlobalTheory.KeyVals
end GlobalTheory.KeyVals


