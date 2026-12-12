-- Prove2me | Definitions.hex_20.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfNormProdAevalEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfNormProdAevalEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:50:33.867489+00:00
-- url     : https://prove2.me/theorems/20b88e70-abb1-54c5-a2fb-fbf08ec9a2b8
-- title:
--   Eq Of Norm Prod Aeval Eq
-- statement:
--   Definitions and structural lemmas for Eq Of Norm Prod Aeval Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfNormProdAevalEq.lean

import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PadicRootNorm
open Polynomial Filter Topology
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.PadicRootNorm


