-- Prove2me | solution 1 for GlobalTheory.UT.SmallPoint.gtV_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:47:35.604975+00:00
-- url     : https://prove2.me/submissions/fd895b9f-c217-414b-9072-37f30300b774

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_c5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EndoEqOfSections
import Definitions.hex_82.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTerms
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamCoefVal
import Definitions.hex_af.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralSectionUnitAt
import Definitions.hex_e5.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsValEqOfNonneg
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameVal
import Theorems.hex_d9.hex_a8.Thm_GlobalTheory_UT_CoefBasic_cst_eq
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_66.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isZero_iff
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.SmallPoint
open CoefBasic
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V} (hϖ : Irreducible ϖ)
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
  {v : AddValuation F (WithTop ℚ)} (hv : ValOver ϖ F v)
variable {hϖ hv}
namespace GlobalTheory.UT.SmallPoint
theorem _root_.solution {o : GtPtF D.toPre F} (ho : o.IsZero) : GtV hϖ hv o 0 := by
  intro χ
  obtain ⟨hb, hs⟩ := (isZero_iff o).1 ho
  obtain ⟨t, ht, vt⟩ := exists_gen D.toPre.P.isLB (φ' := TWM.gtφO hϖ hv (D := D) 1 χ) (ε' := DegPre.gtε)
    (fun U _ h => by
      rw [Fintype.prod_empty]
      simp [Fin.prod_univ_four, TWM.gtφO, DegPre.gtε])
    (LB.oneGen D.toPre.P.L (Y := (TWM.TO hϖ hv).left))
    (fun i j => (map_one _).trans ((congrArg₂ (· * ·) (Fintype.prod_empty _) (map_one _)).trans (_root_.mul_one _)).symm)
  have e₁ : TWM.ιS hϖ hv ≫ (1 : _ ⟶ D.toPre.P.A) = 1 := MonObj.comp_one _
  have e₂ := comp_cP D.toPre (TWM.ιS hϖ hv) χ
  refine ⟨_, fun i => ?_, t, ht, 1, by rw [v.map_one]; rfl, fun z J hJ => ?_⟩
  · rw [hb]
    fin_cases i
    · refine congrArg (fun q : TF (R := V) F ⟶ D.toPre.P.A => q.left)
        (show cP D.toPre _ χ * 1 = TWM.ιS hϖ hv ≫ (cP D.toPre _ χ * 1) from ?_)
      rw [_root_.mul_one, _root_.mul_one, e₂]
    · exact congrArg (fun q : TF (R := V) F ⟶ D.toPre.P.A => q.left) e₂.symm
    · exact congrArg (fun q : TF (R := V) F ⟶ D.toPre.P.A => q.left) e₁.symm
    · exact congrArg (fun q : TF (R := V) F ⟶ D.toPre.P.A => q.left) e₁.symm
  · rw [hs χ z J hJ, vt _ _ z J hJ, val_one, cst_eq, map_one, _root_.one_mul]
end GlobalTheory.UT.SmallPoint
