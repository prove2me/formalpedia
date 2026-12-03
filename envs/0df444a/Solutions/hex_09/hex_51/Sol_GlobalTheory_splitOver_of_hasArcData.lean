-- Prove2me | solution 1 for GlobalTheory.splitOver_of_hasArcData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:29:13.11664+00:00
-- url     : https://prove2.me/submissions/ab186b12-86fb-4b11-adc3-745700c164f9

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_70.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIsSemiAbelianIsGt
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_c6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAbelianSchemeThick
import Definitions.hex_1c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyGtCoordOfIsGt
import Definitions.hex_d2.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitOverOfHasArcData
import Theorems.hex_12.hex_41.Thm_GlobalTheory_ArcSplit_exists_iso_of_coord
import Theorems.hex_8b.hex_7d.Thm_GlobalTheory_ArcSplit_nonempty_coord_pullback
import Theorems.hex_5d.hex_db.Thm_GlobalTheory_ArcSplit_exists_iso_of_generic
import Theorems.hex_c8.hex_cc.Thm_GlobalTheory_ArcSplit_mk_C_constantCoeff
import Theorems.hex_ff.hex_91.Thm_GlobalTheory_ArcSplit_bijective_mk_C
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_24.hex_c0.Thm_GlobalTheory_GtBaseChange_isGt_extBC
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_82.hex_1c.Thm_GlobalTheory_exists_isSemiAbelian_isGt
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_79.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGt_of_iso
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory
open ArcSplit
namespace GlobalTheory
theorem _root_.solution : Laws → Laws2 → Laws3 → HomExtSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (W₀ : ValuationSubring ℂ) (Y : Model Xo c (c.V W₀).subtype) (O' : Type) [CommRing O'] [IsDomain O'] [CharZero O'] (b : c.V W₀ →+* O') (a : ArcIn D l (c.V W₀).subtype O' b), IsDiscreteValuationRing O' → ∀ (χ : Sp (PowerSeries O') ⟶ Y.X) (t : SAB H (Sp (PowerSeries O'))) (_ : SABMap t Y.t χ), Y.HasArcData a (IsLocalRing.maximalIdeal (PowerSeries (FractionRing O'))) ((PowerSeries.C (R := FractionRing O')).comp (algebraMap O' _)) PowerSeries.X (spMap (PowerSeries.map (algebraMap O' (FractionRing O'))) ≫ χ) → SplitOver t.G (Ideal.span {(PowerSeries.X : PowerSeries O')}) := by
  intro hL _ _ hExt E _ _ _ H D l Xo c W₀ Y O' _ _ _ b a hO χ t m hA
  obtain ⟨t', m', P, φ, -, w, e, hφ, hw, -, -, hc, -⟩ := hA
  have hG := hL.globalFns
  obtain ⟨G, _, hGs, hGt⟩ := exists_isSemiAbelian_isGt hG _ (extOf a.D₀)
  have := hGs.comm
  let K' := FractionRing O'
  let I := IsLocalRing.maximalIdeal (PowerSeries K')
  let K := PowerSeries K' ⧸ I ^ (0 + 1)
  let f : O' →+* PowerSeries K' := (PowerSeries.C (R := K')).comp (algebraMap O' K')
  have hb := bijective_mk_C K'
  let ε : K' ≃+* K := RingEquiv.ofBijective _ hb
  have hK : IsField K := ε.symm.toMulEquiv.isField (Field.toIsField K')
  letI : Algebra O' K := ((Ideal.Quotient.mk (I ^ (0 + 1))).comp f).toAlgebra
  have : IsFractionRing O' K :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors O') (AlgEquiv.ofRingEquiv (f := ε) fun _ => rfl)
  have hX : PowerSeries.X ∈ I ^ (0 + 1) := by
    rw [zero_add, pow_one, show I = _ from PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.subset_span rfl
  obtain ⟨g'⟩ := nonempty_coord_pullback hG hφ w hw e.symm.toAddEquiv
    (fun y => by have := hc (e.symm y); rwa [e.apply_symm_apply] at this) I 0 G hGt
  obtain ⟨F₁, hF₁⟩ := exists_iso_of_coord hG (P.U.gt 0) g'
  let ev : PowerSeries O' →+* O' := PowerSeries.constantCoeff
  let A := (Over.pullback (spMap ev)).obj t.G
  have e₁ : thick (PowerSeries K') I 0 ≫ spMap f = spMap (algebraMap O' K) := (spMap_comp _ _).symm
  have e₂ : thick (PowerSeries K') I 0 ≫ spMap (PowerSeries.map (algebraMap O' K')) =
      spMap (algebraMap O' K) ≫ spMap ev := by
    refine (spMap_comp _ _).symm.trans (Eq.trans (congrArg spMap (RingHom.ext fun s => ?_)) (spMap_comp _ _))
    refine (mk_C_constantCoeff hX _).symm.trans (congrArg (fun x => Ideal.Quotient.mk _ (PowerSeries.C x)) ?_)
    rfl
  obtain ⟨F₀, hF₀, -⟩ := grpPullback_iso
    (((isGrpPullback_pullback A (spMap (algebraMap O' K))).comp (isGrpPullback_pullback t.G (spMap ev))).comp m.cart)
    (((isGrpPullback_pullback t'.G (thick (PowerSeries K') I 0)).comp m'.cart).congr
      (by rw [← Category.assoc, e₂]) rfl)
  obtain ⟨F₂, hF₂, -⟩ := grpPullback_iso
    (((isGrpPullback_pullback _ (thick (PowerSeries K') I 0)).comp (isGrpPullback_pullback G (spMap f))).congr e₁ rfl)
    (isGrpPullback_pullback G (spMap (algebraMap O' K)))
  obtain ⟨F, hF⟩ := exists_iso_of_generic hExt O' K hK A G (IsSemiAbelian.pullback _ t.G t.semi) hGs
    (F₀ ≪≫ F₁ ≪≫ F₂) (inferInstanceAs (IsMonHom (F₀.hom ≫ F₁.hom ≫ F₂.hom)))
  have : IsMonHom F.symm.hom := inferInstanceAs (IsMonHom F.inv)
  obtain ⟨d⟩ := isGt_of_iso F.symm hGt
  let J : Ideal (PowerSeries O') := Ideal.span {PowerSeries.X}
  let s : O' →+* PowerSeries O' ⧸ J := (Ideal.Quotient.mk J).comp PowerSeries.C
  have e₃ : spMap s ≫ spMap ev = spMap (Ideal.Quotient.mk J) :=
    (spMap_comp _ _).symm.trans (congrArg spMap (RingHom.ext (mk_C_constantCoeff (Ideal.subset_span rfl))))
  obtain ⟨F₃, hF₃, -⟩ := grpPullback_iso
    (((isGrpPullback_pullback A (spMap s)).comp (isGrpPullback_pullback t.G (spMap ev))).congr e₃ rfl)
    (isGrpPullback_pullback t.G (spMap (Ideal.Quotient.mk J)))
  exact ⟨_, isGt_of_iso F₃ (GtBaseChange.isGt_extBC (spMap s) _ A d)⟩
end GlobalTheory
