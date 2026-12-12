-- Prove2me | Definitions.hex_f0.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionFieldMapFiniteOfFiniteInjectiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionFieldMapFiniteOfFiniteInjectiveStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:53:51.970348+00:00
-- url     : https://prove2.me/theorems/f06df8aa-1aed-5c09-8594-b22398a92577
-- title:
--   Fraction Field Map Finite Of Finite Injective Statement
-- statement:
--   Definitions and structural lemmas for Fraction Field Map Finite Of Finite Injective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FractionFieldMapFiniteOfFiniteInjectiveStatement.lean

import Mathlib
import Definitions.hex_ae.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionFieldMapFiniteOfFiniteInjective
import Definitions.hex_d2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracMapAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.GenDesc


