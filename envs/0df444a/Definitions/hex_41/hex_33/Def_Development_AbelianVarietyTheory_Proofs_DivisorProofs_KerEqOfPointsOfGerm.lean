-- Prove2me | Definitions.hex_41.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqOfPointsOfGerm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqOfPointsOfGerm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T05:36:47.981483+00:00
-- url     : https://prove2.me/theorems/41334c69-530c-5d65-b5c2-8a028a2684af
-- title:
--   Ker Eq Of Points Of Germ
-- statement:
--   Definitions and structural lemmas for Ker Eq Of Points Of Germ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerEqOfPointsOfGerm.lean

import Definitions.hex_13.hex_12.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainFibFinite
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_68.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_JetGlue
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open scoped CategoryTheory.Obj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IwLevel
namespace GlobalTheory.IwLevel.KerDet
variable {k : Type} [Field k]
def InK {A B : Over (Sp k)} [GrpObj B] (π : A ⟶ B) {T : Scheme.{0}} (y : T ⟶ A.left) : Prop :=
  ∃ z : T ⟶ Sp k, z ≫ (η[B]).left = y ≫ π.left
end GlobalTheory.IwLevel.KerDet
namespace GlobalTheory.IwLevel.KerDet
variable {k : Type} [Field k]
variable [IsAlgClosed k]
end GlobalTheory.IwLevel.KerDet
namespace GlobalTheory.IwLevel.KerDet
variable {k : Type} [Field k] [IsAlgClosed k]
end GlobalTheory.IwLevel.KerDet
namespace GlobalTheory.IwLevel
end GlobalTheory.IwLevel


