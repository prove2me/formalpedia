-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_pullbackHomAlong_trans_7022e5d4a998
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:24:45.350531+00:00
-- url     : https://prove2.me/submissions/27b8fb20-5f84-4869-8c00-e7541001281d

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_cc.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHom
import Definitions.hex_75.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadNbhd
import Definitions.hex_11.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHomNbhd
import Definitions.hex_fd.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsInvOpenInsideRat
import Definitions.hex_7c.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadHom
import Theorems.hex_33.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Model_pullbackCompIso_trans_7dfe8b4dd54d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
variable {S T Y Z : Scheme.{0}}
namespace GroundTheory.Heights₂.Heights.Model
theorem _root_.solution {g₁ : S ⟶ T} {g₂ : T ⟶ Y} {h : Y ⟶ Z} {k₂ : T ⟶ Z} {k : S ⟶ Z}
    {g : S ⟶ Y} (e₂ : g₂ ≫ h = k₂) (e₁ : g₁ ≫ k₂ = k) (eg : g₁ ≫ g₂ = g) (e : g ≫ h = k)
    {F G : Z.Modules}
    (ψ : (Scheme.Modules.pullback h).obj F ⟶ (Scheme.Modules.pullback h).obj G) :
    pullbackHomAlong e₁ (pullbackHomAlong e₂ ψ) = pullbackHomAlong e ψ := by
  have hF := pullbackCompIso_trans e₂ e₁ eg e F
  have hG := pullbackCompIso_trans e₂ e₁ eg e G
  subst eg
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id] at hF hG
  have hG' : (pullbackCompIso e (Iso.refl ((Scheme.Modules.pullback h).obj G))).inv =
      (Scheme.Modules.pullbackComp g₁ g₂).inv.app _ ≫
        (Scheme.Modules.pullback g₁).map (pullbackCompIso e₂ (Iso.refl _)).inv ≫
          (pullbackCompIso e₁ (Iso.refl _)).inv := by
    apply Iso.inv_ext
    rw [← hG]
    simp [← Functor.map_comp_assoc]
  unfold pullbackHomAlong
  rw [← hF, hG']
  have nat : (Scheme.Modules.pullbackComp g₁ g₂).hom.app _ ≫ (Scheme.Modules.pullback (g₁ ≫ g₂)).map ψ ≫
      (Scheme.Modules.pullbackComp g₁ g₂).inv.app _ =
      (Scheme.Modules.pullback g₁).map ((Scheme.Modules.pullback g₂).map ψ) := by
    rw [← (Scheme.Modules.pullbackComp g₁ g₂).hom.naturality_assoc ψ]
    simp
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% nat]
end GroundTheory.Heights₂.Heights.Model
