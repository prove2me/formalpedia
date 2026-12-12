-- Prove2me | Definitions.hex_dc.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusEndomorphismUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusEndomorphismUnique
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:29:49.762464+00:00
-- url     : https://prove2.me/theorems/dc476784-ec27-58b6-997f-5fe5b6024b98
-- title:
--   Frobenius Endomorphism Unique
-- statement:
--   Definitions and structural lemmas for Frobenius Endomorphism Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusEndomorphismUnique.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_ff.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyHomExtPoints
import Definitions.hex_25.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusEndomorphismStatement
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
namespace GlobalTheory.AV.AbVar
end GlobalTheory.AV.AbVar


