-- Prove2me | solution 1 for GlobalTheory.UU.mul_self_eq_one_of_weilIs_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:57:12.381497+00:00
-- url     : https://prove2.me/submissions/c9406941-bd44-41ee-bbea-647139ba2787

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_56.hex_44.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_MulSelfEqOneOfWeilIsInv
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_d5.hex_06.Thm_GlobalTheory_UU_cubWeil_iff_weilIs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UU
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] [IsCommMonObj B] {T : Over S}
namespace GlobalTheory.UU
theorem _root_.solution (hG : GlobalFnsSt) (hB : IsAbelianScheme B) {L : RigLB B} {c : CubicalStr B L}
    {N : ℕ} {x y : T ⟶ B} {ζ : Γ(T.left, ⊤)ˣ} (h : CubWeil c N x y ζ) (h' : WeilIs B L.L N x y ζ⁻¹) : ζ * ζ = 1 :=
  mul_eq_one_iff_eq_inv.2 (h.unique ((cubWeil_iff_weilIs hG hB h.1 h.2.1 _).2 h'))
end GlobalTheory.UU
