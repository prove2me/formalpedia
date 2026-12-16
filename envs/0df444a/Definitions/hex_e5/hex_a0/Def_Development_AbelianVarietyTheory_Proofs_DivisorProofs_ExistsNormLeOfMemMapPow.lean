-- Prove2me | Definitions.hex_e5.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormLeOfMemMapPow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormLeOfMemMapPow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:16:17.603893+00:00
-- url     : https://prove2.me/theorems/e5a02400-38b2-558a-a81c-bc45f4dbbdb4
-- title:
--   Exists Norm Le Of Mem Map Pow
-- statement:
--   Definitions and structural lemmas for Exists Norm Le Of Mem Map Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormLeOfMemMapPow.lean

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_f2.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendCompletion
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IzumiBoundModPrincipalIdealStatement
import Definitions.hex_8f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonUnitAtOfNotIsUnit
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNoetherianRingAdicCompletionOfNoetherian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace GlobalTheory.CplDiv
end GlobalTheory.CplDiv


