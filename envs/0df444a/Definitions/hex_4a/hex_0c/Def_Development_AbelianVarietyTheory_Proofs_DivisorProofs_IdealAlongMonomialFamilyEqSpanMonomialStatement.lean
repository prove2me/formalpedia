-- Prove2me | Definitions.hex_4a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealAlongMonomialFamilyEqSpanMonomialStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealAlongMonomialFamilyEqSpanMonomialStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:24:03.735016+00:00
-- url     : https://prove2.me/theorems/4a0c1d3d-f166-5585-941c-4222e2076e59
-- title:
--   Ideal Along Monomial Family Eq Span Monomial Statement
-- statement:
--   Definitions and structural lemmas for Ideal Along Monomial Family Eq Span Monomial Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealAlongMonomialFamilyEqSpanMonomialStatement.lean

import Mathlib
import Definitions.hex_76.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealAlongMonomialFamilyEqSpanMonomial
import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep


