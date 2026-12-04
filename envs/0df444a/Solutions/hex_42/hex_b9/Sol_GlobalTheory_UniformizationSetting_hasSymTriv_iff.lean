-- Prove2me | solution 1 for GlobalTheory.UniformizationSetting.hasSymTriv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:22:24.704995+00:00
-- url     : https://prove2.me/submissions/0ae0dc70-2f54-40f6-9a20-d291f64e9efc

import Mathlib
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfLevel
import Definitions.hex_e2.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLevelIso
import Theorems.hex_a6.hex_a0.Thm_GlobalTheory_UniformizationSetting_thickMap_pr
import Theorems.hex_8c.hex_7e.Thm_GlobalTheory_UniformizationSetting_level_iff
import Theorems.hex_03.hex_22.Thm_GlobalTheory_UniformizationSetting_level_lift
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_2f.hex_6e.Thm_GlobalTheory_UU_exists_isLevelCP
import Theorems.hex_60.hex_4b.Thm_GlobalTheory_UniformizationSetting_symTriv_compat
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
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
theorem _root_.solution (hG : IsSemiAbelian G) {P : CP G} {P₀ : CP (thickObj V 𝔪 0 G)} (h₀ : IsLevelCP 𝔪 0 P₀ P)
    {i₀ : splitTorus (Lv 𝔪 0) X ⟶ thickObj V 𝔪 0 G} (F : FormalTorus 𝔪 i₀) :
    F.HasSymTriv P ↔ ∃ σ : CubTriv P₀.c i₀, σ.Even := by
  obtain ⟨i, hom, rfl, compat⟩ := F
  refine Iff.trans ⟨fun ⟨σ, _⟩ => ⟨σ 0⟩, fun h => ?_⟩ (level_iff h₀ (hom 0))
  have all : ∀ e, Nonempty (SymTriv P ((i e).left ≫ pr 𝔪 e G) (torus_w (i e))) := fun e => by
    induction e with
    | zero => exact h
    | succ e ih =>
      obtain ⟨P₁, h₁⟩ := exists_isLevelCP 𝔪 e P
      obtain ⟨P₂, h₂⟩ := exists_isLevelCP 𝔪 (e + 1) P
      exact (level_iff h₂ (hom _)).2 (level_lift hG h₁ h₂ (hom _) (hom _) (compat e) ((level_iff h₁ (hom _)).1 ih))
  have ej : ∀ e, SplitTorus.bcMap (thickTrans V 𝔪 e) X ≫ (i (e + 1)).left ≫ pr 𝔪 (e + 1) G =
      (i e).left ≫ pr 𝔪 e G := fun e => by
    rw [← Category.assoc, torusCompat_iff.1 (compat e), Category.assoc, thickMap_pr]
  exact ⟨fun e => (all e).some, fun e => symTriv_compat (all (e + 1)).some (all e).some (thickTrans_comp V 𝔪 e) (ej e)⟩
end GlobalTheory.UniformizationSetting
