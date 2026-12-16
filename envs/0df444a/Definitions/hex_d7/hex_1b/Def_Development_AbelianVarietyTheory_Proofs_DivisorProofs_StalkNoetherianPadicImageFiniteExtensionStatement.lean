-- Prove2me | Definitions.hex_d7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkNoetherianPadicImageFiniteExtensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkNoetherianPadicImageFiniteExtensionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:59:37.938563+00:00
-- url     : https://prove2.me/theorems/d71b0d62-3a87-5764-a32e-f25126ec6422
-- title:
--   Stalk Noetherian Padic Image Finite Extension Statement
-- statement:
--   Definitions and structural lemmas for Stalk Noetherian Padic Image Finite Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StalkNoetherianPadicImageFiniteExtensionStatement.lean

import Mathlib
import Definitions.hex_6e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkNoetherianPadicImageFiniteExtension
import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_bb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PadicIntermediateFieldIntRingCompleteDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


