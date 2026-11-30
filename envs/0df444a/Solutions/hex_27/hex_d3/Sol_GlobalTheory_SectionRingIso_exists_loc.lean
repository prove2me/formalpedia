-- Prove2me | solution 1 for GlobalTheory.SectionRingIso.exists_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:35:29.966413+00:00
-- url     : https://prove2.me/submissions/b39be66e-b49c-41e8-9897-e1d7fbb5b3f7

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
import Theorems.hex_95.hex_33.Thm_GlobalTheory_SectionRingIso_stalkMap_gs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SectionRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {X X' Y Z : Scheme.{0}}
namespace GlobalTheory.SectionRingIso
theorem _root_.solution {L : LB X} {L' : LB X'} (Φ : X' ⟶ X) {n m : ℕ} (t : H0 L m) (s : H0 L' n) (j : Fin 1 → L.ι)
    (k : Fin 1 → L'.ι) (W : X'.Opens) (h₁ : W ≤ Φ ⁻¹ᵁ ch L j) (h₂ : W ≤ ch L' k)
    (hu : ∀ x ∈ W, IsUnit (vl t (𝟙 X' ≫ Φ) x j * vl s (𝟙 X') x k)) :
    ∃ f : Γ(X', W)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z), r z ∈ W →
      (gm r z W f).val = vl t (r ≫ Φ) z j * vl s r z k := by
  let F : Γ(X', W) := (X'.presheaf.map (homOfLE h₁).op).hom ((Φ.app (ch L j)).hom (t.f j)) *
    (X'.presheaf.map (homOfLE h₂).op).hom (s.f k)
  have hg : ∀ x (hx : x ∈ W), gs (𝟙 X') x W F = vl t (𝟙 X' ≫ Φ) x j * vl s (𝟙 X') x k := by
    intro x hx
    rw [gs_mul _ x _ hx, gs_res _ x h₁ hx]
    erw [gs_res _ x h₂ hx]
    erw [gs_pull (𝟙 X') Φ x _ (h₁ hx)]
  have hF : IsUnit F := by
    refine RingedSpace.isUnit_of_isUnit_germ X'.toRingedSpace W F fun x hx => ?_
    have e := gs_eq (𝟙 X') x W hx F
    have h0 := hu x hx
    rw [← hg x hx, e] at h0
    exact h0
  refine ⟨hF.unit, fun Z r z hz => ?_⟩
  rw [← gs_unit r z W hz, IsUnit.unit_spec]
  have e1 := stalkMap_gs r (𝟙 X') z W hz F
  rw [Category.comp_id] at e1
  rw [← e1, hg (r z) hz, map_mul]
  have e2 := stalkMap_gs r (𝟙 X' ≫ Φ) z (ch L j) (h₁ hz) (t.f j)
  have e3 := stalkMap_gs r (𝟙 X') z (ch L' k) (h₂ hz) (s.f k)
  rw [Category.id_comp] at e2
  rw [Category.comp_id] at e3
  erw [e2, e3]
end GlobalTheory.SectionRingIso
