-- Prove2me | Definitions.hex_54.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalAbelianSchemeTorsionRationalFieldPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalAbelianSchemeTorsionRationalFieldPoint
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T00:07:39.241068+00:00
-- url     : https://prove2.me/theorems/54122286-a860-5155-bf1a-cd5a20fcf2ea
-- title:
--   Universal Abelian Scheme Torsion Rational Field Point
-- statement:
--   Definitions and structural lemmas for Universal Abelian Scheme Torsion Rational Field Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniversalAbelianSchemeTorsionRationalFieldPoint.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_73.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueFullLevel
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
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
noncomputable section
namespace GlobalTheory.XFTorsion
open GlobalTheory.FullLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.XFTorsion


