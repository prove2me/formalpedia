-- Prove2me | Definitions.hex_4e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleExtensionDescendedSemiAbelian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleExtensionDescendedSemiAbelian
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T00:21:54.124992+00:00
-- url     : https://prove2.me/theorems/4ecf1978-7096-5a05-997c-4cc97eff2d9d
-- title:
--   Exists Line Bundle Extension Descended Semi Abelian
-- statement:
--   Definitions and structural lemmas for Exists Line Bundle Extension Descended Semi Abelian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleExtensionDescendedSemiAbelian.lean

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_be.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleExtensionAtBoundaryPointStatement
import Definitions.hex_20.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleSpreadFromLocalSchemeStatement
import Definitions.hex_4e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedLineBundleExtensionOfLocalStatement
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
namespace GlobalTheory.DescLBExt
end GlobalTheory.DescLBExt


