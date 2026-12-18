-- Prove2me | Definitions.hex_3b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedSymmetricCubicalBundleExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedSymmetricCubicalBundleExtension
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T01:16:22.79017+00:00
-- url     : https://prove2.me/theorems/3b5eab71-ac78-50ee-96b9-dbad2f8095ce
-- title:
--   Exists Rigidified Symmetric Cubical Bundle Extension
-- statement:
--   Definitions and structural lemmas for Exists Rigidified Symmetric Cubical Bundle Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRigidifiedSymmetricCubicalBundleExtension.lean

import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_24.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCubicalRigidifiedExtension
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleExtensionDescendedSemiAbelianStatement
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
noncomputable section
namespace GlobalTheory.BundleExt
end GlobalTheory.BundleExt


