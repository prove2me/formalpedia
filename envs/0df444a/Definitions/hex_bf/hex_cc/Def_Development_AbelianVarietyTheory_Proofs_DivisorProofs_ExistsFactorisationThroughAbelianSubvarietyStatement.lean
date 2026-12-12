-- Prove2me | Definitions.hex_bf.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorisationThroughAbelianSubvarietyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorisationThroughAbelianSubvarietyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:28:23.87133+00:00
-- url     : https://prove2.me/theorems/bfcc254b-0841-5c5a-a5a1-8914f15074a8
-- title:
--   Exists Factorisation Through Abelian Subvariety Statement
-- statement:
--   Definitions and structural lemmas for Exists Factorisation Through Abelian Subvariety Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFactorisationThroughAbelianSubvarietyStatement.lean

import Mathlib
import Definitions.hex_b9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorisationThroughAbelianSubvariety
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


