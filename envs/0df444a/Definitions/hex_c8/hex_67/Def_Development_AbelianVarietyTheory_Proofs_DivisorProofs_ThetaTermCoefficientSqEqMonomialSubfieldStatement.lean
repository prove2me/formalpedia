-- Prove2me | Definitions.hex_c8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTermCoefficientSqEqMonomialSubfieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTermCoefficientSqEqMonomialSubfieldStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T02:49:56.489417+00:00
-- url     : https://prove2.me/theorems/c867434b-b1e7-58e2-881a-6825b94c6c43
-- title:
--   Theta Term Coefficient Sq Eq Monomial Subfield Statement
-- statement:
--   Definitions and structural lemmas for Theta Term Coefficient Sq Eq Monomial Subfield Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTermCoefficientSqEqMonomialSubfieldStatement.lean

import Mathlib
import Definitions.hex_15.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTermCoefficientSqEqMonomialSubfield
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


