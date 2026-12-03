-- Prove2me | solution 1 for GlobalTheory.ThetaUnit.res_mem_secOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:00:50.129445+00:00
-- url     : https://prove2.me/submissions/cdc8ece6-cc9d-4784-af6d-d0498546a842

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Theorems.hex_06.hex_3c.Thm_GlobalTheory_ThetaUnit_gs_secOn
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
namespace GlobalTheory.ThetaUnit
theorem _root_.solution {V W : X.Opens} (hW : W ≤ V) {s : ∀ j, Γ(X, V ⊓ L.U j)} (hs : s ∈ secOn L V) :
    (fun j => resG X (inf_le_inf_right _ hW) (s j)) ∈ secOn L W := fun j j' => fn_ext fun y hy => by
  have h₁ : (𝟙 X : X ⟶ X) y ∈ W ⊓ L.U j := hy.1
  have h₂ : (𝟙 X : X ⟶ X) y ∈ W ⊓ L.U j' := ⟨hy.1.1, hy.2⟩
  exact ((gs_res (𝟙 X) y _ hy _).trans (gs_res (𝟙 X) y _ h₁ _)).trans
    ((gs_secOn hs (𝟙 X) y (hW hy.1.1) hy.1.2 hy.2).trans (Eq.symm ((gs_mul (𝟙 X) y _ hy _ _).trans
      (congrArg₂ (· * ·) ((gs_res (𝟙 X) y _ hy _).trans (gs_unit (𝟙 X) y (L.U j ⊓ L.U j') ⟨hy.1.2, hy.2⟩ _))
        ((gs_res (𝟙 X) y _ hy _).trans (gs_res (𝟙 X) y _ h₂ _))))))
end GlobalTheory.ThetaUnit
