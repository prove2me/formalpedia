-- Prove2me | Definitions.hex_ac.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetAevalEqProdArootsCharpolyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetAevalEqProdArootsCharpolyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:16:17.735851+00:00
-- url     : https://prove2.me/theorems/acf1da77-9118-558b-98a1-85e338415523
-- title:
--   Det Aeval Eq Prod Aroots Charpoly Statement
-- statement:
--   Definitions and structural lemmas for Det Aeval Eq Prod Aroots Charpoly Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetAevalEqProdArootsCharpolyStatement.lean

import Mathlib
import Definitions.hex_d6.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetAevalEqProdArootsCharpoly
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


