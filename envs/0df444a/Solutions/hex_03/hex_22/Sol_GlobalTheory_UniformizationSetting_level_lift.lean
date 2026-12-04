-- Prove2me | solution 1 for GlobalTheory.UniformizationSetting.level_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:11:04.350925+00:00
-- url     : https://prove2.me/submissions/8d2bc2ce-9503-4ab0-ba09-426c47a4e178

import Mathlib
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfLevel
import Definitions.hex_e2.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLevelIso
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_21.hex_92.Thm_GlobalTheory_TrivDescentCompare_exists_even_lift
import Theorems.hex_4d.hex_28.Thm_GlobalTheory_UU_TowerEx_exists_isCPMap_thickMap
import Theorems.hex_11.hex_a7.Thm_GlobalTheory_UU_TowerEx_isGrpPullback_thickMap
import Theorems.hex_71.hex_97.Thm_GlobalTheory_UU_TowerEx_isNilpotent_max
import Theorems.hex_4f.hex_a5.Thm_GlobalTheory_UniformizationSetting_exists_even_lift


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU
open GlobalTheory.IndefiniteRowSideFullHecke.AlgebraLevelSetting (SymTriv Level Step FormalTorus Lv pr torus_w)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UniformizationSetting
variable {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {G : Over (Spec (CommRingCat.of V))} [GrpObj G]
  [IsCommMonObj G] {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
local notation "𝔪" => IsLocalRing.maximalIdeal V
namespace GlobalTheory.UniformizationSetting
theorem _root_.solution (hG : IsSemiAbelian G) {P : CP G} {e : ℕ} {P₁ : CP (thickObj V 𝔪 e G)}
    {P₂ : CP (thickObj V 𝔪 (e + 1) G)} (h₁ : IsLevelCP 𝔪 e P₁ P) (h₂ : IsLevelCP 𝔪 (e + 1) P₂ P)
    {i₁ : splitTorus (Lv 𝔪 e) X ⟶ thickObj V 𝔪 e G} {i₂ : splitTorus (Lv 𝔪 (e + 1)) X ⟶ thickObj V 𝔪 (e + 1) G}
    (m₁ : IsMonHom i₁) (m₂ : IsMonHom i₂) (hi : TorusCompat (thickTrans V 𝔪 e) (thickMap V 𝔪 e G) i₁ i₂)
    (h : ∃ σ : CubTriv P₁.c i₁, σ.Even) : ∃ σ : CubTriv P₂.c i₂, σ.Even := by
  have := hG.smooth
  have := hG.geomConnected
  have hs : Smooth (thickObj V 𝔪 (e + 1) G).hom := inferInstanceAs (Smooth (pullback.snd _ _))
  have hc : GeometricallyConnected (thickObj V 𝔪 (e + 1) G).hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd _ _))
  obtain ⟨_, hP⟩ := TowerEx.exists_isCPMap_thickMap h₁ h₂
  exact exists_even_lift (TowerEx.isNilpotent_max (e + 1)) _ (Ideal.Quotient.factor_surjective _) _ _
    (TowerEx.isGrpPullback_thickMap _ e G) hP hi h
end GlobalTheory.UniformizationSetting
