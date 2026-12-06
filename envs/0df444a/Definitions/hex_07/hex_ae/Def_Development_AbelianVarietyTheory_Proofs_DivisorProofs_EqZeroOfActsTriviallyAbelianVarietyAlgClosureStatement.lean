-- Prove2me | Definitions.hex_07.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfActsTriviallyAbelianVarietyAlgClosureStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfActsTriviallyAbelianVarietyAlgClosureStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T21:20:43.83037+00:00
-- url     : https://prove2.me/theorems/07aeb650-4f68-5762-9eec-fd284f598921
-- title:
--   Eq Zero Of Acts Trivially Abelian Variety Alg Closure Statement
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Acts Trivially Abelian Variety Alg Closure Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfActsTriviallyAbelianVarietyAlgClosureStatement.lean

import Mathlib
import Definitions.hex_21.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfActsTriviallyAbelianVarietyAlgClosure
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_94.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardAbelianVarietyTorsionSepClosedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory


