-- Prove2me | Definitions.hex_65.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTateGaloisActionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTateGaloisActionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-15T22:42:11.995823+00:00
-- url     : https://prove2.me/theorems/65508194-2350-5806-aed9-bd4dabb88b42
-- title:
--   Frobenius Tate Galois Action Statement
-- statement:
--   Definitions and structural lemmas for Frobenius Tate Galois Action Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusTateGaloisActionStatement.lean

import Mathlib
import Definitions.hex_9c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTateGaloisAction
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


