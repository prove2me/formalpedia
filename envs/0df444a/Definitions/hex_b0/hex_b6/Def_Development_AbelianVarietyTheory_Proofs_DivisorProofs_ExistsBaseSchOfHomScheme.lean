-- Prove2me | Definitions.hex_b0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseSchOfHomScheme
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseSchOfHomScheme
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T00:29:28.982931+00:00
-- url     : https://prove2.me/theorems/b0b6c5e8-276f-524e-9cc0-bd03585a2d99
-- title:
--   Exists Base Sch Of Hom Scheme
-- statement:
--   Definitions and structural lemmas for Exists Base Sch Of Hom Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseSchOfHomScheme.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_f7.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShimuraObjectPullbackCompCancel
import Definitions.hex_fd.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypePreimageFromSpecStalk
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
noncomputable section
namespace GlobalTheory.UCanon.BaseSch
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.UCanon.BaseSch
namespace GlobalTheory.UCanon.BaseSch
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.UCanon.BaseSch
namespace GlobalTheory.UCanon.BaseSch
end GlobalTheory.UCanon.BaseSch


