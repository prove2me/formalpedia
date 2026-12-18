-- Prove2me | Definitions.hex_1c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointDefinedOverSubfieldOfIsIntegralHom
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointDefinedOverSubfieldOfIsIntegralHom
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T00:11:01.58801+00:00
-- url     : https://prove2.me/theorems/1ca311fa-8ab8-5ee9-bfe1-4a75472570c6
-- title:
--   Point Defined Over Subfield Of Is Integral Hom
-- statement:
--   Definitions and structural lemmas for Point Defined Over Subfield Of Is Integral Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointDefinedOverSubfieldOfIsIntegralHom.lean

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DefOverIntegral
end GlobalTheory.DefOverIntegral


