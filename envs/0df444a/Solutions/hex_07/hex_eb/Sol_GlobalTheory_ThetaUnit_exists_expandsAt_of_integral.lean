-- Prove2me | solution 1 for GlobalTheory.ThetaUnit.exists_expandsAt_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:33:39.406888+00:00
-- url     : https://prove2.me/submissions/12573f64-344f-453b-9ac9-002e1f08aa3d

import Mathlib
import Definitions.hex_8a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfAppEqZero
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecIsMulOfSval
import Definitions.hex_e6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecBGenerates
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_51.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_StalkMapInjectiveOfFlat
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_98.hex_eb.Thm_GlobalTheory_IndivisibleSection_sval_of_secIsMul
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_da.hex_06.Thm_GlobalTheory_IntegralExpansion_prB_app_injective
import Theorems.hex_73.hex_be.Thm_GlobalTheory_IntegralExpansion_secIsMul_of_secScal
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_a9.hex_b6.Thm_GlobalTheory_expandsAt_cancel_of_ne_zero
import Theorems.hex_d6.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
namespace GlobalTheory.ThetaUnit
theorem _root_.solution [IsNoetherianRing R] (hI : I ≤ maximalIdeal R) (U : Unif I D A G)
    [GeometricallyConnected G.hom] {k : ℕ} (hk : 1 ≤ k) (Φ : Fam D.toPre (FractionRing R) k)
    (f : ∀ α, D.toPre.SecB k α)
    (hf : ∀ α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing R) α) (DegPre.famε k) (Φ.s α)
      (D.toPre.famφB α) (DegPre.famε k) (f α) (DegPre.prB D.toPre (FractionRing R)).left 1) :
    ∃ σ : H0 U.LG.L k, ∀ e : ℕ, U.ExpandsAt e k σ f := by
  obtain ⟨s, ⟨r, hr, σ₁, f₁, -, hf₁, hE₁⟩, -⟩ := (U.expand k hk).2 Φ
  have h₁ : ∀ α, SecIsMul D.toPre.P.A.hom r (f₁ α) (f α) := fun α =>
    IntegralExpansion.secIsMul_of_secScal D.toPre.P.isLB _ (IntegralExpansion.prB_app_injective D.toPre) (hf α)
      (by rw [Over.w (DegPre.prB D.toPre (FractionRing R))]; exact hf₁ α)
  have := U.smooth
  have hJac : I ≤ Ideal.jacobson ⊥ := by rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  obtain ⟨σ, hσ⟩ := GermDiv.main R I hJac G _ (LB.isLB_linComb U.LG.isLB _ _) σ₁ r hr fun n y j hj => by
    obtain ⟨jL, rfl⟩ : ∃ jL, j = fun _ => jL := ⟨j 0, funext fun i => congrArg j (Subsingleton.elim i 0)⟩
    obtain ⟨S, hS⟩ := expandsAt_val U.toUnifPre n k σ₁ f₁ (hE₁ n)
    obtain ⟨J, hJ⟩ := exists_good' D.toPre.P.isLB y
    have H := (hS _ (𝟙 _) y J hJ).2 jL (Set.mem_iInter.1 hj 0)
    have hc : pGl U.toUnifPre n ≫ D.toPre.P.A.hom = fGl I G n ≫ G.hom :=
      (Over.w (U.gt n).pG).trans (Over.w (fstG I n G)).symm
    simp only [Category.id_comp] at H
    refine (Units.dvd_mul_left.1 (H ▸ Finset.dvd_sum fun α _ => ?_) : _ ∣ sv U.toUnifPre k σ₁ (fGl I G n) y jL)
    rw [sval_of_secIsMul (h₁ α) _ y hJ, hc, _root_.mul_assoc]
    exact dvd_mul_right _ _
  exact ⟨σ, expandsAt_cancel_of_ne_zero R I D A G U.toUnifPre k r hr σ σ₁ f f₁ hσ h₁ hE₁⟩
end GlobalTheory.ThetaUnit
