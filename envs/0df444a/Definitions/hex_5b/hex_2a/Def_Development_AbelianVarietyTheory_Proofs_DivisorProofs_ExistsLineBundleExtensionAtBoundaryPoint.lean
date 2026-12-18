-- Prove2me | Definitions.hex_5b.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleExtensionAtBoundaryPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleExtensionAtBoundaryPoint
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-17T23:53:12.654494+00:00
-- url     : https://prove2.me/theorems/5b2ac63e-44a3-5ed8-8b27-634d3fe1b0fe
-- title:
--   Exists Line Bundle Extension At Boundary Point
-- statement:
--   Definitions and structural lemmas for Exists Line Bundle Extension At Boundary Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleExtensionAtBoundaryPoint.lean

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_cf.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionAtBoundary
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
namespace GlobalTheory.BdStalkExt
end GlobalTheory.BdStalkExt


