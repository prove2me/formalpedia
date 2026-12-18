-- Prove2me | Definitions.hex_fd.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypePreimageFromSpecStalk
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypePreimageFromSpecStalk
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:10:11.339643+00:00
-- url     : https://prove2.me/theorems/fd59f955-2139-5f96-839e-42a74cac5d56
-- title:
--   Ess Finite Type Preimage From Spec Stalk
-- statement:
--   Definitions and structural lemmas for Ess Finite Type Preimage From Spec Stalk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EssFiniteTypePreimageFromSpecStalk.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_3d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegResidueFieldOfIsOpenImmersion
import Definitions.hex_3d.hex_06.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_RegularSmooth
import Definitions.hex_30.hex_2c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_RegDom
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SmoothStalk
end GlobalTheory.SmoothStalk


