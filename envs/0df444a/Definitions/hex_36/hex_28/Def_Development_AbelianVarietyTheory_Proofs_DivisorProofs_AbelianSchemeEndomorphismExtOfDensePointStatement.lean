-- Prove2me | Definitions.hex_36.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeEndomorphismExtOfDensePointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeEndomorphismExtOfDensePointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:45:14.688136+00:00
-- url     : https://prove2.me/theorems/362856ed-343f-596e-bff4-7901393d5e67
-- title:
--   Abelian Scheme Endomorphism Ext Of Dense Point Statement
-- statement:
--   Definitions and structural lemmas for Abelian Scheme Endomorphism Ext Of Dense Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeEndomorphismExtOfDensePointStatement.lean

import Mathlib
import Definitions.hex_45.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeEndomorphismExtOfDensePoint
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open GlobalTheory
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


