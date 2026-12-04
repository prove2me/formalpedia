-- Prove2me | solution 1 for GlobalTheory.PowLevelCompat.box_gen_val_along
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:31:58.649246+00:00
-- url     : https://prove2.me/submissions/cf36a61e-411c-410d-b2af-85642bb40055

import Mathlib
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_a7.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifBaseChangeSt
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_f4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BoxLeOfComp
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPull
import Definitions.hex_a3.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPow
import Theorems.hex_82.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gm_linCombIso
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.PowLevelCompat
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.PowLevelCompat
theorem _root_.solution {X X' Y Z : Scheme.{0}} {M : LB X} {M' : LB X'} {j : ℕ} {pr : Fin j → (X' ⟶ X)}
    (w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))) {K : Type} [Fintype K] {Y₀ : Scheme.{0}}
    {φ' : K → (Y ⟶ X')} {φ : Fin j → K → (Y₀ ⟶ X)} {ε : K → ℤ} {ρ : Fin j → (Y ⟶ Y₀)}
    (hψ : ∀ i a, φ' a ≫ pr i = ρ i ≫ φ i a) (t' : LB.Gen (LB.LinComb M' φ' ε))
    (t : ∀ i, LB.Gen (LB.LinComb M (φ i) ε))
    (H : LB.Gen.Maps (LB.linCombIso w φ' ε) t'
      (GeneratorPullback.boxGen M pr φ' ε (fun i => GeneratorPullback.pullAlong M (pr i) (ρ i) (φ i) ε φ' (hψ i) (t i))))
    (r : Z ⟶ Y) (y : Z) {J J'} (hJ : Good M y J) (hJ' : Good M' y J') :
    (∏ a, bw w (r ≫ φ' a) y (fun i => J ((r ≫ φ' a) ≫ pr i)) (J' (r ≫ φ' a)) ^ ε a) * val t' r y J' =
      ∏ i, val (t i) (r ≫ ρ i) y J := by
  have hm : r y ∈ LB.wchart (LB.LinComb M pr (fun _ => 1)) φ' (fun a i => J ((r ≫ φ' a) ≫ pr i)) ⊓
      LB.wchart M' φ' (fun a => J' (r ≫ φ' a)) :=
    ⟨Set.mem_iInter.2 fun a => Set.mem_iInter.2 fun i => hJ ((r ≫ φ' a) ≫ pr i),
      Set.mem_iInter.2 fun a => hJ' (r ≫ φ' a)⟩
  have E := congrArg (gm r y (LB.wchart (LB.LinComb M pr (fun _ => 1)) φ' (fun a i => J ((r ≫ φ' a) ≫ pr i)) ⊓
    LB.wchart M' φ' (fun a => J' (r ≫ φ' a))))
    (H (fun a i => J ((r ≫ φ' a) ≫ pr i), fun a => J' (r ≫ φ' a)))
  have E₁ := gm_linCombIso w φ' ε r y _ _ hm
  refine ((map_mul _ _ _).trans (congrArg₂ (· * ·) E₁ (gm_res r y inf_le_right hm _))).symm.trans
    (E.symm.trans ((gm_res r y inf_le_left hm _).trans ?_))
  refine (map_prod (gm r y (LB.wchart (LB.LinComb M pr (fun _ => 1)) φ' (fun a i => J ((r ≫ φ' a) ≫ pr i))))
    (fun i => res (GeneratorPullback.box_le M pr φ' (fun a i => J ((r ≫ φ' a) ≫ pr i)) i)
      ((GeneratorPullback.pullAlong M (pr i) (ρ i) (φ i) ε φ' (hψ i) (t i)).s (fun a _ => J ((r ≫ φ' a) ≫ pr i))))
      Finset.univ).trans
    (Finset.prod_congr rfl fun i _ => ?_)
  rw [val_of (t i) (r ≫ ρ i) y J (fun a => J ((r ≫ φ' a) ≫ pr i))
    (fun a => congrArg J (by rw [Category.assoc, Category.assoc, hψ]))]
  have h₁ := GeneratorPullback.box_le M pr φ' _ i hm.1
  have h₂ : ρ i (r y) ∈ LB.wchart M (φ i) (fun a => J ((r ≫ φ' a) ≫ pr i)) :=
    Set.mem_iInter.2 fun a => (congrArg (fun g => g y ∈ M.U (J ((r ≫ φ' a) ≫ pr i)))
      (show (r ≫ φ' a) ≫ pr i = (r ≫ ρ i) ≫ φ i a by rw [Category.assoc, Category.assoc, hψ])).mp (hJ _)
  exact (gm_res r y (GeneratorPullback.box_le M pr φ' _ i) hm.1 _).trans ((gm_res r y _ h₁ _).trans (gm_pull r (ρ i) y _ h₂ _))
end GlobalTheory.PowLevelCompat
