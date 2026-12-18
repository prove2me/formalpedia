-- Prove2me | Definitions.hex_d2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrAlgClosedResidueInjectiveLocalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrAlgClosedResidueInjectiveLocalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T00:56:59.140863+00:00
-- url     : https://prove2.me/theorems/d27dc654-46ff-5536-8b68-b452715ca567
-- title:
--   Exists Complete Dvr Alg Closed Residue Injective Local Statement
-- statement:
--   Definitions and structural lemmas for Exists Complete Dvr Alg Closed Residue Injective Local Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteDvrAlgClosedResidueInjectiveLocalStatement.lean

import Mathlib
import Definitions.hex_02.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrAlgClosedResidueInjectiveLocal
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


