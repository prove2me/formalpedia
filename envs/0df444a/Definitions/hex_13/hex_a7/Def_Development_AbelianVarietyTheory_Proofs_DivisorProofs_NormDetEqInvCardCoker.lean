-- Prove2me | Definitions.hex_13.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDetEqInvCardCoker
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDetEqInvCardCoker
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:54:47.147902+00:00
-- url     : https://prove2.me/theorems/13a72742-1f85-5a5c-a6e5-23747eb7fcc3
-- title:
--   Norm Det Eq Inv Card Coker
-- statement:
--   Definitions and structural lemmas for Norm Det Eq Inv Card Coker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormDetEqInvCardCoker.lean

import Mathlib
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
noncomputable section
namespace GlobalTheory
namespace DetIndexPadic
end DetIndexPadic
end GlobalTheory


