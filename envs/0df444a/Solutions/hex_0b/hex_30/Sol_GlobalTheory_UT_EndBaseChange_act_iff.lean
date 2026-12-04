-- Prove2me | solution 1 for GlobalTheory.UT.EndBaseChange.act_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:39:35.228604+00:00
-- url     : https://prove2.me/submissions/72b81be6-996e-4e33-8a3b-7f2cc8864de9

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLinearOfIsPullUniformisation
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkBaseChange
import Definitions.hex_8f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniformizationEndomorphismOfLinear
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvr
import Theorems.hex_c3.hex_c6.Thm_GlobalTheory_UT_EndBaseChange_cancel_iff
import Theorems.hex_1d.hex_0b.Thm_GlobalTheory_PullLinear_ext_of_iso_pullback
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_bd.hex_52.Thm_P2M_GlobalTheory_TorusCoordPull_exists_good__38f148e1dff0
import Theorems.hex_c5.hex_01.Thm_P2M_GlobalTheory_UT_OLinEnd_prod_O__inv_e4161887929d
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.EndBaseChange
open GlobalTheory.ArcPull GlobalTheory.PullLinear
open GlobalTheory.PsiEvenPull (proj)
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
variable {φ : R →+* R'} {D : DegPre R} {D' : DegPre R'} (hD : IsPullDeg φ D D')
namespace GlobalTheory.UT.EndBaseChange
theorem _root_.solution {a : D.P.A ⟶ D.P.A} {a' : D'.P.A ⟶ D'.P.A} (ha : a'.left ≫ proj hD = proj hD ≫ a.left)
    {h : D.X → D.X} {h' : D'.X → D'.X} (hx : ∀ χ, hD.xe (h' χ) = h (hD.xe χ))
    (u : ∀ χ, LB.Gen (LB.LinComb D.P.L (Sum.elim (D.Oφ (𝟙 _) (h χ)) (D.Oφ a χ)) (Sum.elim Oε Oinvε)))
    (u' : ∀ χ, LB.Gen (LB.LinComb D'.P.L (Sum.elim (D'.Oφ (𝟙 _) (h' χ)) (D'.Oφ a' χ)) (Sum.elim Oε Oinvε)))
    (vu : ∀ χ (T : Over (Spec (CommRingCat.of R'))) (p : T ⟶ D'.P.A) (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z) J J',
        Good D.P.L z J → Good D'.P.L z J' → val (u (hD.xe χ)) ((r ≫ p.left) ≫ proj hD) z J =
          (∏ k, om hD.w z J J' (r ≫ D'.Oφ p (h' χ) k) ^ Oinvε k)⁻¹ *
            (∏ k, om hD.w z J J' (r ≫ D'.Oφ (p ≫ a') χ k) ^ Oinvε k) * val (u' χ) (r ≫ p.left) z J')
    {F : Type} [Field F] [Algebra (FractionRing R) F] [Algebra (FractionRing R') F]
    {g₁ g₂ : GtPtF D F} {g₁' g₂' : GtPtF D' F} (h₁ : IsPullGtF φ hD F g₁ g₁') (h₂ : IsPullGtF φ hD F g₂ g₂') :
    (g₂.b = g₁.b ≫ a ∧ ∀ χ z J, Good D.P.L z J →
      val (g₂.s χ) (𝟙 _) z J = val (g₁.s (h χ)) (𝟙 _) z J * val (u χ) g₁.b.left z J) ↔
    (g₂'.b = g₁'.b ≫ a' ∧ ∀ χ z J, Good D'.P.L z J →
      val (g₂'.s χ) (𝟙 _) z J = val (g₁'.s (h' χ)) (𝟙 _) z J * val (u' χ) g₁'.b.left z J) := by
  have hb : (g₁'.b ≫ a').left ≫ proj hD = (g₁.b ≫ a).left := by
    rw [Over.comp_left, Over.comp_left, Category.assoc, ha, ← Category.assoc]
    exact congrArg (· ≫ _) h₁.1
  have hiff : g₂.b = g₁.b ≫ a ↔ g₂'.b = g₁'.b ≫ a' :=
    ⟨fun H => ext_of_iso_pullback _ hD.e (h₂.1.trans ((congrArg (·.left) H).trans hb.symm)),
      fun H => Over.OverMorphism.ext (h₂.1.symm.trans ((congrArg (·.left ≫ proj hD) H).trans hb))⟩
  rw [hiff]
  refine and_congr_right fun H => ?_
  have key : ∀ χ (y : Sp F) J J', Good D.P.L y J → Good D'.P.L y J' →
      (vS (g₂.s (hD.xe χ)) y J = vS (g₁.s (h (hD.xe χ))) y J * val (Z := Sp F) (u (hD.xe χ)) g₁.b.left y J ↔
        vS (g₂'.s χ) y J' = vS (g₁'.s (h' χ)) y J' * val (Z := Sp F) (u' χ) g₁'.b.left y J') := by
    intro χ y J J' hJ hJ'
    have e₁ : vS (g₁.s (hD.xe (h' χ))) y J =
        (∏ k, om hD.w y J J' (𝟙 (Sp F) ≫ D'.Oφ g₁'.b (h' χ) k) ^ Oinvε k) * vS (g₁'.s (h' χ)) y J' :=
      (pullGt_val hD h₁ (h' χ) (𝟙 _) hJ hJ').trans (congrArg₂ (· * ·)
        (OLinEnd.prod_Oφ_inv D' g₁'.b (h' χ) (fun q => om hD.w y J J' (𝟙 (Sp F) ≫ q))).symm rfl)
    have e₂ : vS (g₂.s (hD.xe χ)) y J =
        (∏ k, om hD.w y J J' (𝟙 (Sp F) ≫ D'.Oφ (g₁'.b ≫ a') χ k) ^ Oinvε k) * vS (g₂'.s χ) y J' := by
      rw [← H]
      exact (pullGt_val hD h₂ χ (𝟙 _) hJ hJ').trans (congrArg₂ (· * ·)
        (OLinEnd.prod_Oφ_inv D' g₂'.b χ (fun q => om hD.w y J J' (𝟙 (Sp F) ≫ q))).symm rfl)
    have e₃ : val (Z := Sp F) (u (hD.xe χ)) g₁.b.left y J =
        (∏ k, om hD.w y J J' (𝟙 (Sp F) ≫ D'.Oφ g₁'.b (h' χ) k) ^ Oinvε k)⁻¹ *
          (∏ k, om hD.w y J J' (𝟙 (Sp F) ≫ D'.Oφ (g₁'.b ≫ a') χ k) ^ Oinvε k) *
          val (Z := Sp F) (u' χ) g₁'.b.left y J' :=
      (congrArg (fun q => val (Z := Sp F) (u (hD.xe χ)) q y J)
        ((congrArg (· ≫ proj hD) (Category.id_comp _)).trans h₁.1).symm).trans
        ((vu χ _ g₁'.b (Sp F) (𝟙 _) y J J' hJ hJ').trans (congrArg₂ (· * ·) rfl
          (congrArg (fun q => val (Z := Sp F) (u' χ) q y J') (Category.id_comp _))))
    rw [hx] at e₁
    rw [e₁, e₂, e₃]
    exact cancel_iff _ _ _ _ _
  constructor
  · intro H χ y J' hJ'
    obtain ⟨J, hJ⟩ := DegPull.exists_good' D.P.isLB (Z := Sp F) y
    exact (key χ y J J' hJ hJ').1 (H _ y J hJ)
  · intro H χ y J hJ
    obtain ⟨χ, rfl⟩ := hD.xe.surjective χ
    obtain ⟨J', hJ'⟩ := DegPull.exists_good' D'.P.isLB (Z := Sp F) y
    exact (key χ y J J' hJ hJ').2 (H _ y J' hJ')
end GlobalTheory.UT.EndBaseChange
