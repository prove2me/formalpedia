-- Prove2me | Definitions.hex_97.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedSymmetricCubicalBundleExtensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedSymmetricCubicalBundleExtensionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:31:45.548203+00:00
-- url     : https://prove2.me/theorems/977a3fb8-75c1-54cb-a352-5c318fbd2286
-- title:
--   Exists Rigidified Symmetric Cubical Bundle Extension Statement
-- statement:
--   Definitions and structural lemmas for Exists Rigidified Symmetric Cubical Bundle Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRigidifiedSymmetricCubicalBundleExtensionStatement.lean

import Mathlib
import Definitions.hex_3b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedSymmetricCubicalBundleExtension
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


