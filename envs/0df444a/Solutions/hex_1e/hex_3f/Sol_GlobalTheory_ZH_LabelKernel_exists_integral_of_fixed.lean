-- Prove2me | solution 1 for GlobalTheory.ZH.LabelKernel.exists_integral_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:53:17.388567+00:00
-- url     : https://prove2.me/submissions/d4358b61-0004-45df-840a-338d46bf86b7

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_5e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FurtherLawsOfLaws
import Definitions.hex_88.hex_20.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointsIntegral
import Definitions.hex_cc.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueTorusExtensionPointOfGroupPoint
import Definitions.hex_3e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPointQkStatement
import Definitions.hex_a3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUOfIntegralTorsionPoint
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbeddingStatement
import Definitions.hex_79.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LabelMapKernelEqIntegralTorsion
import Theorems.hex_ee.hex_ff.Thm_GlobalTheory_ZH_LabelKernel_gm_spMap
import Theorems.hex_82.hex_a7.Thm_GlobalTheory_ZH_LabelKernel_germTop_injective
import Theorems.hex_2a.hex_35.Thm_GlobalTheory_ZH_LabelKernel_mem_of_mem
import Theorems.hex_6a.hex_07.Thm_GlobalTheory_ZH_LabelKernel_ext_of_separated
import Theorems.hex_93.hex_3d.Thm_GlobalTheory_ZH_LabelKernel_toUnit_left
import Theorems.hex_0f.hex_23.Thm_GlobalTheory_ZH_LabelKernel_base_injective
import Theorems.hex_0e.hex_25.Thm_GlobalTheory_ZH_LabelKernel_spMap_jFK
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_4f.hex_46.Thm_GlobalTheory_CoordAdd_toUnit_left
import Theorems.hex_2e.hex_0d.Thm_GlobalTheory_FixedPoint_existsUnique_factor_of_isAlgClosed
import Theorems.hex_25.hex_34.Thm_GlobalTheory_FixedPoint_point_ext
import Theorems.hex_37.hex_30.Thm_GlobalTheory_GaloisDescent_mem_range_algebraMap_of_forall_algEquiv
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_87.hex_04.Thm_GlobalTheory_TorsionIntegral_exists_finset_extend
import Theorems.hex_51.hex_da.Thm_GlobalTheory_TorsionIntegral_exists_good_global
import Theorems.hex_56.hex_d7.Thm_GlobalTheory_TorsionIntegral_exists_torsion_extend
import Theorems.hex_60.hex_c6.Thm_GlobalTheory_TorsionIntegral_exists_unit_of_pow
import Theorems.hex_d8.hex_2a.Thm_GlobalTheory_TorsionIntegral_germTop_specMap
import Theorems.hex_94.hex_64.Thm_GlobalTheory_TorsionIntegral_gm_injective
import Theorems.hex_df.hex_45.Thm_GlobalTheory_TorsionIntegral_toStalkField_surjective
import Theorems.hex_15.hex_af.Thm_GlobalTheory_TorusToProper_point_ext
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_14.hex_25.Thm_P2M_GlobalTheory_TorsionIntegral_gt__comp_44a8eff960f5
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.LabelKernel
open GlobalTheory.TorsionIntegral
variable {V : Type} [CommRing V] [IsDomain V] {F : Type} [Field F] [Algebra (FractionRing V) F]
namespace GlobalTheory.ZH.LabelKernel
theorem _root_.solution [ValuationRing V] [CharZero V] [IsAlgClosed F] {D : DegPre V} {N : ℕ} (hN : 1 ≤ N)
    (g : GtPtF D F) (hg : UU.GtTors D N g)
    (hb : ∀ σ : F ≃ₐ[FractionRing V] F, g.b.left = spMap (σ : F →+* F) ≫ g.b.left)
    (hs : ∀ (σ : F ≃ₐ[FractionRing V] F) χ,
      LB.Gen.Corr D.P.L _ _ _ _ (g.s χ) (LB.pullGen D.P.L _ _ (g.s χ) (spMap (σ : F →+* F)))) :
    ∃ g' : GtPt D (𝟙_ (Over (Sp V))), GtPt.IsPullF F (toUnit (TF (R := V) F)).left g' g ∧
      ∃ h, GtPt.IsNsmul N g' h ∧ h.IsZero := by
  have := D.P.isAb.proper
  have : CharZero (FractionRing V) := charZero_of_injective_algebraMap (IsFractionRing.injective V _)
  obtain ⟨b₀, hb₀⟩ := (FixedPoint.existsUnique_factor_of_isAlgClosed (K₀ := FractionRing V) (L := F) g.b.left
    fun σ => (hb σ).symm).exists
  have hw : b₀ ≫ D.P.A.hom = jK V :=
    FixedPoint.point_ext (K₁ := F) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ D.P.A.hom) hb₀).trans (Over.w g.b)))
  obtain ⟨S₀, hS₀⟩ := exists_finset_extend D.P.A b₀ hw
  obtain ⟨l, hl₁, hl₂⟩ := hS₀ V (IsFractionRing.injective V _) fun x _ => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := V) x
    have hb' := nonZeroDivisors.ne_zero hb
    exact ⟨a, b, hb', div_mul_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective V _)).2 hb')⟩
  let b' : 𝟙_ (Over (Sp V)) ⟶ D.P.A := Over.homMk l (hl₂.trans (Spec.map_id _))
  let φ := toUnit (TF (R := V) F)
  have hbb : φ ≫ b' = g.b := Over.OverMorphism.ext
    ((Category.assoc _ _ _).trans ((congrArg (jFK (R := V) F ≫ ·) hl₁).trans hb₀))
  let z : Sp F := IsLocalRing.closedPoint F
  have hρ := germTop_injective base_injective (toUnit_left (V := V) (F := F)) z
  have he := ext_of_separated (B := D.P.A) base_injective (toUnit_left (V := V) (F := F))
  have : PreValuationRing Γ(Sp V, ⊤) :=
    Function.Surjective.preValuationRing (R := V) (Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of V)).inv).2
  obtain ⟨J₀, hJ₀, h₀⟩ := exists_good_global (Y := Sp V) D.P.isLB φ.left z (IsLocalRing.closedPoint V)
    (fun U y hy => (IsLocalRing.specializes_closedPoint y).mem_open U.isOpen hy) he
  refine exists_torsion_extend φ z (mem_of_mem base_injective toUnit_left z) (gm_injective (Y := Sp V) φ.left z hρ) he
    hJ₀ h₀ g hg b' hbb Set.univ Submodule.span_univ ?_
  rintro χ - ⟨u, hu⟩
  obtain ⟨x, hx⟩ := toStalkField_surjective F z (val (g.s χ) (𝟙 _) z J₀).val
  obtain ⟨y, rfl⟩ : x ∈ Set.range (algebraMap (FractionRing V) F) :=
    GaloisDescent.mem_range_algebraMap_of_forall_algEquiv x fun σ => (toStalkField F z).injective (by
      have e := (val_corr hJ₀ (hs σ χ) (𝟙 _)).trans (val_pull hJ₀ _ _ _)
      rw [Category.id_comp] at e
      have e' := val_of (g.s χ) (spMap (σ : F →+* F)) z J₀ (fun k => J₀ (𝟙 _ ≫ DegPre.gtφ D F g.b χ k)) fun k => by
        refine congrArg J₀ ?_
        rw [Category.id_comp, gtφ_comp φ hbb χ k, ← Category.assoc]
        exact congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ jK V) (spMap_jFK σ)))
      exact (gm_spMap (σ : F →+* F) z _ (hJ₀.mem _ (𝟙 _)) _ x hx).trans
        ((congrArg Units.val (e.trans e').symm).trans hx.symm))
  have hfrac : val (g.s χ) (𝟙 _) z J₀ ∈ fracUnits (germTop (Y := Sp V) φ.left z) := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := V) y
    have hb' := (map_ne_zero_iff _ (base_injective (V := V) (F := F))).2 (nonZeroDivisors.ne_zero hb)
    have k : ∀ c : V, germTop (Y := Sp V) φ.left z ((Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom c) =
        toStalkField F z (algebraMap (FractionRing V) F (algebraMap V _ c)) := fun c =>
      (congrArg (fun q : Sp F ⟶ Sp V => germTop q z _) toUnit_left).trans (germTop_specMap _ z c)
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom a, (Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom b, ?_, ?_⟩
    · rw [k]
      exact (Ne.isUnit hb').map _
    · rw [k, k]
      refine (congrArg (· * _) hx.symm).trans ((map_mul _ _ _).symm.trans (congrArg _ ?_))
      rw [map_div₀]
      exact div_mul_cancel₀ _ hb'
  obtain ⟨u', hu'⟩ := exists_unit_of_pow hρ hfrac hN (u := u)
    ((gm_val φ.left z ⊤ trivial u).symm.trans (congrArg Units.val hu))
  exact ⟨u', Units.ext ((gm_val φ.left z ⊤ trivial u').trans hu')⟩
end GlobalTheory.ZH.LabelKernel
