-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.sec_of_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:24:33.926838+00:00
-- url     : https://prove2.me/submissions/46d209f1-ff0e-4cc3-b613-bee962e219f9

import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_f3.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ScaleGenIsGen
import Definitions.hex_36.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SecMoveK
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_9f.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_trF_self
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y : Scheme.{0}} {K K' : Type} [Fintype K] [Fintype K']
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {M : LB X} {M' : LB X'} (hM : M.IsLB) (hM' : M'.IsLB) {φ : K → (Y ⟶ X)} {ε : K → ℤ} {φ' : K' → (Y ⟶ X')}
    {ε' : K' → ℤ} (u : ∀ p q, Γ(Y, LB.wchart M φ p ⊓ LB.wchart M' φ' q)ˣ)
    (hu : ∀ (y : Y) p p' q q', y ∈ LB.wchart M φ p → y ∈ LB.wchart M φ p' → y ∈ LB.wchart M' φ' q → y ∈ LB.wchart M' φ' q' →
      gm (𝟙 Y) y _ (u p q) * trF φ ε (𝟙 Y) y p p' = trF φ' ε' (𝟙 Y) y q q' * gm (𝟙 Y) y _ (u p' q'))
    (s : LB.Sec (LB.LinComb M φ ε)) : ∃ s' : LB.Sec (LB.LinComb M' φ' ε'), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) p q,
      r z ∈ LB.wchart M φ p → r z ∈ LB.wchart M' φ' q →
      gs r z (LB.wchart M' φ' q) (s'.f q) = (gm r z _ (u p q)).val * gs r z (LB.wchart M φ p) (s.f p) := by
  have ch : ∀ y : Y, ∃ p, y ∈ LB.wchart M φ p := fun y => by
    choose p hp using fun k => exists_chart hM (φ k y)
    exact ⟨p, Set.mem_iInter.2 hp⟩
  let sp : ∀ p q, Γ(Y, LB.wchart M φ p ⊓ LB.wchart M' φ' q) := fun p q =>
    (u p q).val * (Y.presheaf.map (homOfLE (inf_le_left : LB.wchart M φ p ⊓ LB.wchart M' φ' q ≤ LB.wchart M φ p)).op).hom (s.f p)
  have hv : ∀ {Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z) p q (h : r z ∈ LB.wchart M φ p ⊓ LB.wchart M' φ' q),
      gs r z _ (sp p q) =
        (gm r z _ (u p q)).val * gs r z (LB.wchart M φ p) (s.f p) := fun r z p q h =>
    (gs_mul r z _ h _ _).trans (congrArg₂ (· * ·) (gs_unit r z _ h _) (gs_res r z _ h _))
  have tr : ∀ (y : Y) p p' q q', y ∈ LB.wchart M φ p → y ∈ LB.wchart M φ p' → y ∈ LB.wchart M' φ' q → y ∈ LB.wchart M' φ' q' →
      (gm (𝟙 Y) y _ (u p q)).val * gs (𝟙 Y) y (LB.wchart M φ p) (s.f p) =
        (trF φ' ε' (𝟙 Y) y q q').val * ((gm (𝟙 Y) y _ (u p' q')).val * gs (𝟙 Y) y (LB.wchart M φ p') (s.f p')) :=
    fun y p p' q q' a b c d => by
      rw [sec_trans s (𝟙 Y) y a b, ← _root_.mul_assoc, ← Units.val_mul, hu y p p' q q' a b c d, Units.val_mul, _root_.mul_assoc]
  have glue : ∀ q, ∃ f : Γ(Y, LB.wchart M' φ' q), ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) p, r z ∈ LB.wchart M φ p →
      r z ∈ LB.wchart M' φ' q → gs r z _ f = (gm r z _ (u p q)).val * gs r z (LB.wchart M φ p) (s.f p) := fun q => by
    obtain ⟨f, hf, -⟩ := Y.sheaf.existsUnique_gluing' (fun p => LB.wchart M φ p ⊓ LB.wchart M' φ' q) (LB.wchart M' φ' q)
      (fun _ => homOfLE inf_le_right) (fun y hy => let ⟨p, hp⟩ := ch y; TopologicalSpace.Opens.mem_iSup.2 ⟨p, hp, hy⟩)
      (fun p => sp p q) fun p p' => fn_ext fun y hy =>
        ((gs_res _ y inf_le_left hy _).trans ((hv _ y p q hy.1).trans ((tr y p p' q q hy.1.1 hy.2.1 hy.1.2 hy.1.2).trans (by
          rw [trF_self hM' _ _ (𝟙 Y) y hy.1.2, Units.val_one, _root_.one_mul])))).trans
          ((gs_res _ y inf_le_right hy _).trans (hv _ y p' q hy.2)).symm
    exact ⟨f, fun Z r z p a b => (gs_res r z inf_le_right (show r z ∈ LB.wchart M φ p ⊓ LB.wchart M' φ' q from ⟨a, b⟩) f).symm.trans
      ((congrArg _ (hf p)).trans (hv r z p q ⟨a, b⟩))⟩
  choose f hf using glue
  refine ⟨⟨f, fun q q' => fn_ext fun y hy => ?_⟩, fun Z r z p q => hf q Z r z p⟩
  obtain ⟨p, hp⟩ := ch y
  exact ((gs_res _ y _ hy _).trans ((hf q _ (𝟙 Y) y p hp hy.1).trans (tr y p p q q' hp hp hy.1 hy.2))).trans ((gs_mul _ y _ hy _ _).trans
    (congrArg₂ (· * ·) ((gs_unit _ y _ hy _).trans (congrArg Units.val (gm_linComb M' φ' ε' (𝟙 Y) y q q' hy.1 hy.2)))
      ((gs_res _ y _ hy _).trans (hf q' _ (𝟙 Y) y p hp hy.2)))).symm
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
