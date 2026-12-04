-- Prove2me | solution 1 for GlobalTheory.EigenGerm.dof_of_tangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:04:35.403787+00:00
-- url     : https://prove2.me/submissions/92a15801-66c2-4188-9f12-f1604f592f75

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_11.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffDofSubMem
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveAppTop
import Definitions.hex_a5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharacterEqWeilPairing
import Definitions.hex_bf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralExpansionsOfValuationGeStatement
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FnEigenEquationOfForallGeometricPointStatement
import Definitions.hex_12.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLiftPointTranslationFieldPointStatement
import Definitions.hex_01.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EigenEquationTranslationKernelGenericFibreStatement
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivativeCongruenceGermIntegralTranslate
import Theorems.hex_cd.hex_84.Thm_GlobalTheory_EigenGerm_gs_comp_eq_constVal
import Theorems.hex_a9.hex_3c.Thm_GlobalTheory_EigenGerm_dof_baseChange
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_7a.hex_86.Thm_GlobalTheory_JetSer_FBOf_eq_of_germ
import Theorems.hex_b2.hex_c2.Thm_GlobalTheory_PullGerm_gs_eq_germ_fnVal
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EigenGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt FB FGLaw ev pt Dof)
open GlobalTheory.FieldBaseChange (constVal constVal_specMap gs_scal)
open GlobalTheory.JetSer (fnVal IsSer1)
namespace GlobalTheory.EigenGerm
theorem _root_.solution (hJ : JetSer.JetAlgSt) (hRep : JetSer.RepSt) (hSer : JetSer.SerSt) {V O : Type} [CommRing V]
    [IsLocalRing V] [CommRing O] (β : V →+* O) (I : Ideal O)
    {G : Over (Spec (CommRingCat.of V))} [GrpObj G] {d : ℕ} {x : JetSer.Fam G (Fin d)} (hx : Chart.IsUnivChart G d x)
    (Gl : FGLaw V d) (hGl : JetSer.IsLawOf x Gl.F) {U : G.left.Opens} (hU : ⊤ ≤ η[G].left ⁻¹ᵁ U) {l : ℕ}
    (s : Fin l → Γ(G.left, U)) (S : Fin l → PS V 1 d) (hS : ∀ i, IsSer1 x U (s i) (S i)) (c : Fin l → O)
    {Z : Over (Spec (CommRingCat.of O))} (jZ : Z.left ⟶ G.left)
    (hj : jZ ≫ G.hom = Z.hom ≫ Spec.map (CommRingCat.ofHom β)) (k : Γ(Z.left, ⊤))
    (hall : ∀ (T : Over (Spec (CommRingCat.of V))) (q : T.left ⟶ Z.left) (r g : T ⟶ G), g.left = q ≫ jZ →
      ∀ z : T.left, r.left z ∈ U → (r * g).left z ∈ U →
      ∑ i, constVal (q ≫ Z.hom) z (c i) * gs (r * g).left z U (s i) =
        gs q z ⊤ k * ∑ i, constVal (q ≫ Z.hom) z (c i) * gs r.left z U (s i))
    (e : Fin d → O) (yy : O) (w : Pdiv.specO O (DualNumber (O ⧸ I)) ⟶ Z)
    (φ : Chart.JetR V (Fin d) 1 →+* DualNumber (O ⧸ I))
    (hφ : ∀ i, φ (Chart.zR 1 i) = TrivSqZeroExt.inr (Ideal.Quotient.mk I (e i)))
    (hw : w.left ≫ jZ = Spec.map (CommRingCat.ofHom φ) ≫ (x 1).left)
    (hk : fnVal w.left ⊤ k = 1 + TrivSqZeroExt.inr (Ideal.Quotient.mk I yy)) :
    Dof (fun i => MvPowerSeries.map ((Ideal.Quotient.mk I).comp β) (Gl.F i)) (fun i => Ideal.Quotient.mk I (e i))
        (MvPowerSeries.map (Ideal.Quotient.mk I) (∑ i, MvPowerSeries.C (c i) * MvPowerSeries.map β (S i))) =
      MvPowerSeries.C (Ideal.Quotient.mk I yy) *
        MvPowerSeries.map (Ideal.Quotient.mk I) (∑ i, MvPowerSeries.C (c i) * MvPowerSeries.map β (S i)) := by
  letI : Algebra V (O ⧸ I) := ((Ideal.Quotient.mk I).comp β).toAlgebra
  have hc : φ.comp (algebraMap V _) = (algebraMap O (DualNumber (O ⧸ I))).comp β := by
    have h₁ : Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (algebraMap V _)) =
        Spec.map (CommRingCat.ofHom (algebraMap O (DualNumber (O ⧸ I)))) ≫ Spec.map (CommRingCat.ofHom β) := by
      have a₁ : (x 1).left ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap V _)) := Over.w (x 1)
      have a₂ : w.left ≫ Z.hom = Spec.map (CommRingCat.ofHom (algebraMap O (DualNumber (O ⧸ I)))) := Over.w w
      rw [← a₁, ← a₂, ← Category.assoc, ← hw, Category.assoc, Category.assoc, hj]
    rw [← Spec.map_comp, ← Spec.map_comp] at h₁
    exact congrArg (fun q => q.hom) (Spec.map_injective h₁)
  let φ' : Chart.JetR V (Fin d) 1 →ₐ[V] DualNumber (O ⧸ I) := { φ with commutes' := fun v => RingHom.congr_fun hc v }
  have e₀ : MvPowerSeries.map (Ideal.Quotient.mk I) (∑ i, MvPowerSeries.C (c i) * MvPowerSeries.map β (S i)) =
      ∑ i, MvPowerSeries.C (Ideal.Quotient.mk I (c i)) * MvPowerSeries.map (algebraMap V (O ⧸ I)) (S i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, MvPowerSeries.map_C]
    congr 1
  rw [e₀]
  refine dof_baseChange hJ hRep hSer hx Gl hGl hU s S hS _ _ _ φ' hφ fun A _ _ θ r h₁ h₂ => ?_
  refine JetSer.FBOf.eq_of_germ fun z => ?_
  have H := hall (Chart.sp (R₀ := V) A) (Spec.map (CommRingCat.ofHom θ.toRingHom) ≫ w.left) r
    (Chart.spMap θ ≫ Chart.spMap φ' ≫ x 1) (by rw [Category.assoc, hw]; rfl) z (h₁ trivial) (h₂ trivial)
  let Φ := ((Spec (CommRingCat.of A)).presheaf.germ ⊤ z trivial).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
  have c₀ : ∀ b, constVal (𝟙 (Spec (CommRingCat.of A))) z b = Φ b := fun b => gs_eq _ z ⊤ trivial _
  have c₁ : ∀ o, constVal ((Spec.map (CommRingCat.ofHom θ.toRingHom) ≫ w.left) ≫ Z.hom) z o =
      Φ (θ (TrivSqZeroExt.inl (Ideal.Quotient.mk I o))) := fun o => by
    have a₂ : w.left ≫ Z.hom = Spec.map (CommRingCat.ofHom (algebraMap O (DualNumber (O ⧸ I)))) := Over.w w
    rw [Category.assoc, a₂, constVal_specMap, ← Category.id_comp (Spec.map _), constVal_specMap, c₀]
    rfl
  have c₂ : gs (Spec.map (CommRingCat.ofHom θ.toRingHom) ≫ w.left) z ⊤ k =
      Φ (θ (1 + TrivSqZeroExt.inr (Ideal.Quotient.mk I yy))) := by
    rw [gs_comp_eq_constVal _ _ ⊤ le_top, hk, ← Category.id_comp (Spec.map _), constVal_specMap, c₀]
    rfl
  have c₃ := fun i => PullGerm.gs_eq_germ_fnVal _ U h₁ (s i) z
  have c₄ := fun i => PullGerm.gs_eq_germ_fnVal _ U h₂ (s i) z
  show Φ _ = Φ _
  rw [map_mul, map_sum, map_sum, ← c₂]
  simp only [map_mul, ← c₁]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg _ (c₄ i).symm) (H.trans ?_)
  exact congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ (c₃ i))
end GlobalTheory.EigenGerm
