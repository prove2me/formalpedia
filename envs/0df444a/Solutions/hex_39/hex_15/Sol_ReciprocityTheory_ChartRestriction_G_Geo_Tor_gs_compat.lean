-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.gs_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:05:06.463338+00:00
-- url     : https://prove2.me/submissions/b32cd214-6a3f-4b03-af0d-06c594df8fbb

import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
  IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (s : LB.Sec L) {Z : Scheme.{0}} (r : Z ⟶ X) (z : Z) {j j' : L.ι} (h : r z ∈ L.U j) (h' : r z ∈ L.U j') :
    gs r z _ (s.f j) = (gm r z (L.U j ⊓ L.U j') (L.g j j')).val * gs r z _ (s.f j') := by
  have hjj : r z ∈ L.U j ⊓ L.U j' := ⟨h, h'⟩
  have R : ∀ {W W' : X.Opens} (hle : W' ≤ W) (f : Γ(X, W)) (hw : r z ∈ W'),
      gs r z W f = gs r z W' ((X.presheaf.map (homOfLE hle).op).hom f) := by
    intro W W' hle f hw
    unfold gs
    rw [dif_pos (show r z ∈ W from hle hw), dif_pos hw]
    have n1 := congrArg (fun φ => CommRingCat.Hom.hom φ f) (r.naturality (homOfLE hle).op)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, Quiver.Hom.unop_op] at n1
    rw [n1]
    have g1 := congrArg (fun φ => CommRingCat.Hom.hom φ ((r.app W).hom f))
      (Z.presheaf.germ_res ((TopologicalSpace.Opens.map r.base).map (homOfLE hle)) z hw)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at g1
    rw [g1]
  rw [R (inf_le_left : L.U j ⊓ L.U j' ≤ L.U j) (s.f j) hjj,
    R (inf_le_right : L.U j ⊓ L.U j' ≤ L.U j') (s.f j') hjj, s.2 j j']
  unfold gs
  simp only [dif_pos hjj]
  rw [map_mul, map_mul]
  congr 1
  first
  | rfl
  | (unfold gm; rfl)
  | (unfold gm; simp only [dif_pos hjj]; rfl)
  | (unfold gm; simp only [dif_pos hjj, Units.coe_map, MonoidHom.coe_coe]; rfl)
  | (unfold gm; simp [hjj]; done)
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
