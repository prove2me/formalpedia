-- Prove2me | solution 1 for GlobalTheory.UT.SmallPoint.exists_frame_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:01:14.381728+00:00
-- url     : https://prove2.me/submissions/89189bad-da6b-4210-a969-2f551ce29728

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
import Theorems.hex_71.hex_90.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_UUA_val_powGen__89687e20c37b
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
theorem _root_.solution {m : TWM.TO hϖ hv ⟶ D.toPre.P.A} (G : PGen hϖ hv m) (hG : G.IsGen)
    (G₀ : PGen hϖ hv (1 : _ ⟶ D.toPre.P.A)) (hG₀ : G₀.IsGen) {j : ℕ} {b : TF (R := V) F ⟶ D.toPre.P.A}
    (hb : TWM.ιS hϖ hv ≫ m = b) (w : Frm D.toPre F j b) (hw : w.IsGen) :
    ∃ (c : F) (ω : ℚ), v c = ω ∧ GenV hϖ hv w ω ∧ ∀ z J, Good D.toPre.P.L z J →
      (val w (𝟙 _) z J).val * (val G (TWM.ιS hϖ hv).left z J).val ^ j =
        cst F z c * (val G₀ (TWM.ιS hϖ hv).left z J).val ^ j := by
  have hL := D.toPre.P.isLB
  obtain ⟨W, hW, vW⟩ := exists_gen hL (φ' := TWM.lineφO hϖ hv m) (ε' := DegPre.lineε j)
    (fun U _ h => by
      simp [Fintype.prod_sum_type, Fin.prod_univ_two, TWM.lineφO, DegPre.lineε])
    (LB.mulGen _ _ _ _ _ (GeneratorPullback.powGen _ _ _ G₀ j) (LB.invGen _ _ _ (GeneratorPullback.powGen _ _ _ G j)))
    (mulGen_isGen _ _ _ _ _ _ _ (powGen_isGen _ _ _ _ hG₀ j) (invGen_isGen _ _ _ _ (powGen_isGen _ _ _ _ hG j)))
  have hφ : ∀ i, DegPre.lineφ D.toPre F b i = (TWM.ιS hϖ hv).left ≫ TWM.lineφO hϖ hv m i := fun i => by
    fin_cases i
    · exact congrArg (fun q : TF (R := V) F ⟶ D.toPre.P.A => q.left)
        (MonObj.comp_one (M := D.toPre.P.A) (TWM.ιS hϖ hv)).symm
    · exact congrArg (fun q : TF (R := V) F ⟶ D.toPre.P.A => q.left) hb.symm
  obtain ⟨c, hc, vc⟩ := TWM.exists_ratio (F := F) hL w hw (LB.pullGen _ _ _ W (TWM.ιS hϖ hv).left)
    (pullGen_isGen _ _ _ _ hW _) (fun U _ h => Finset.prod_congr rfl fun i _ => by rw [hφ])
  obtain ⟨ω, hω⟩ := WithTop.ne_top_iff_exists.1 (v.ne_top_iff.2 hc)
  have e : ∀ z J, Good D.toPre.P.L z J →
      (val w (𝟙 _) z J).val = cst F z c * (val W (TWM.ιS hϖ hv).left z J).val := fun z J hJ => by
    have e₁ := val_pull hJ W (TWM.ιS hϖ hv).left (𝟙 _)
    rw [Category.id_comp] at e₁
    exact (vc _ (𝟙 _) z J hJ).trans (congrArg (fun u : _ˣ => cst F z c * u.val) e₁)
  refine ⟨c, ω, hω.symm, ⟨_, hφ, W, hW, c, hω.symm, e⟩, fun z J hJ => ?_⟩
  rw [e z J hJ, vW _ _ z J hJ, val_mul hJ, val_inv, UUA.val_powGen', UUA.val_powGen', _root_.mul_assoc,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel_right, Units.val_pow_eq_pow_val]
end GlobalTheory.UT.SmallPoint
