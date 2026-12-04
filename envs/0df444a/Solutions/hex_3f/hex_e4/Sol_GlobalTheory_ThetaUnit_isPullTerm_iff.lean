-- Prove2me | solution 1 for GlobalTheory.ThetaUnit.isPullTerm_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:00:54.311764+00:00
-- url     : https://prove2.me/submissions/fb771cc0-282f-4d50-9f24-5e3c98cd5ee4

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Theorems.hex_85.hex_a7.Thm_P2M_GlobalTheory_ThetaUnit_fam_B_zero_one_22667efa670f
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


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
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {B₀ : Scheme.{0}} {M₀ : LB B₀} {φ : D.P.A.left ⟶ B₀}
  {w : LB.Iso D.P.L (M₀.pull φ)} {th : M₀.Sec}
namespace GlobalTheory.ThetaUnit
theorem _root_.solution {t : D.SecB 1 0} : IsPullTerm D φ w th t ↔ ∀ (y : D.P.A.left) J j₀, Good D.P.L y J →
    φ y ∈ M₀.U j₀ → gs φ y _ (th.f j₀) = (Geo.Tor.gw w (𝟙 _) y j₀ (J (𝟙 _))).val * sval t (𝟙 _) y J := by
  have ev : ∀ (j : Fin 4 → D.P.L.ι) (j₀ : M₀.ι) (V : D.P.A.left.Opens) (h₁ : V ≤ LB.wchart D.P.L (D.famφB 0) j)
      (h₂ : V ≤ (LB.div (M₀.pull φ) D.P.L).U (fun _ => j₀, j 1)) (h₃ : V ≤ φ ⁻¹ᵁ M₀.U j₀) (y : D.P.A.left), y ∈ V →
      gs (𝟙 _) y V ((φ.appLE _ _ h₃).hom (th.f j₀)) = gs φ y _ (th.f j₀) ∧
      gs (𝟙 _) y V (resG _ h₂ (w.s (fun _ => j₀, j 1)).val * resG _ h₁ (t.f j)) =
        (Geo.Tor.gw w (𝟙 _) y j₀ (j 1)).val * gs (𝟙 _) y (LB.wchart D.P.L (D.famφB 0) j) (t.f j) :=
    fun j j₀ V h₁ h₂ h₃ y hy => ⟨(gs_appLE φ _ _ h₃ (𝟙 _) y hy _).trans (by rw [Category.id_comp]),
      (gs_mul (𝟙 _) y V hy _ _).trans (congrArg₂ (· * ·) ((gs_res (𝟙 _) y h₂ hy _).trans
        (gs_unit (𝟙 _) y _ (h₂ hy) _)) (gs_res (𝟙 _) y h₁ hy _))⟩
  have e₁ : 𝟙 _ ≫ D.famφB 0 1 = 𝟙 D.P.A.left := (Category.id_comp _).trans famφB_zero_one
  refine ⟨fun h y J j₀ hJ hy => ?_, fun h j j₀ V h₁ h₂ h₃ hc => fn_ext fun y hy => ?_⟩
  · let j : Fin 4 → D.P.L.ι := fun k => J (𝟙 _ ≫ D.famφB 0 k)
    have hj : j 1 = J (𝟙 _) := congrArg J e₁
    let V := LB.wchart D.P.L (D.famφB 0) j ⊓ ((M₀.pull φ).U (fun _ => j₀) ⊓ D.P.L.U (j 1))
    have hm : y ∈ V := ⟨hJ.mem _ (𝟙 _), mem_pull.2 hy, hj ▸ hJ (𝟙 _)⟩
    obtain ⟨a₁, a₂⟩ := ev j j₀ V inf_le_left inf_le_right (fun z hz => mem_pull.1 hz.2.1) y hm
    refine a₁.symm.trans ((congrArg _ (h j j₀ V _ _ _ fun k k' e => congrArg (fun q => J (𝟙 _ ≫ q)) e)).trans
      (a₂.trans ?_))
    rw [hj]
    rfl
  · obtain ⟨a₁, a₂⟩ := ev j j₀ V h₁ h₂ h₃ y hy
    obtain ⟨J, hJ, hj⟩ := exists_good D.P.L D.P.isLB y (fun k => 𝟙 _ ≫ D.famφB 0 k) j
      (fun k k' e => hc k k' (by simpa using e)) (fun k => Set.mem_iInter.1 (h₁ hy) k)
    rw [a₁, a₂, h y J j₀ hJ (h₃ hy), sval_of t _ y J j hj, ← hj 1, e₁]
end GlobalTheory.ThetaUnit
