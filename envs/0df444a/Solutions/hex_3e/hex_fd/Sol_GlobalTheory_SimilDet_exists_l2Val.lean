-- Prove2me | solution 1 for GlobalTheory.SimilDet.exists_l2Val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:38:46.129538+00:00
-- url     : https://prove2.me/submissions/d05817ee-95e6-46fe-a2a3-dc1181bb309d

import Mathlib
import Definitions.hex_15.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsGenSimilitudePull
import Definitions.hex_0f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEnumKerTransposeSimilitudePointsStatement
import Definitions.hex_f3.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisedIsoPullbackMulByMStatement
import Definitions.hex_45.hex_60.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisingUnitSimilitudeOriginStatement
import Definitions.hex_0a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BoxProductsBasisSpanPowObjSectionsStatement
import Definitions.hex_54.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSectionBoxProductDivGeneratorStatement
import Definitions.hex_20.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPointThetaPullbacksIsUnitStatement
import Definitions.hex_fc.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_EqOfSimilitudeIsoQuotientKernelInvariantStatement
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSquareDeterminantComparisonIsAlgClosed
import Theorems.hex_ed.hex_2f.Thm_GlobalTheory_SimilDet_eq_zero_of_eigen
import Theorems.hex_49.hex_8f.Thm_GlobalTheory_SimilDet_gs_cst
import Theorems.hex_19.hex_dd.Thm_GlobalTheory_SimilDet_tr_alMap
import Theorems.hex_fd.hex_00.Thm_GlobalTheory_SimilDet_pt_tr
import Theorems.hex_24.hex_92.Thm_GlobalTheory_SimilDet_exists_transl_ratio
import Theorems.hex_65.hex_05.Thm_GlobalTheory_BoxSpan_gs_cst
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_96.hex_3e.Thm_GlobalTheory_SimilPull_exists_gen_similitude_pull
import Theorems.hex_b0.hex_1c.Thm_GlobalTheory_SimilUnit_IsVal_inv
import Theorems.hex_5b.hex_5c.Thm_GlobalTheory_T_boxProducts_basis_span_powObj_sections
import Theorems.hex_2e.hex_77.Thm_GlobalTheory_T_eq_of_similitudeIso_quotient_kernel_invariant
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_T_exists_enum_ker_transpose_similitude_points
import Theorems.hex_86.hex_c2.Thm_GlobalTheory_T_exists_normalised_iso_pullback_mul_by_m
import Theorems.hex_47.hex_18.Thm_GlobalTheory_T_exists_normalising_unit_similitude_origin
import Theorems.hex_55.hex_64.Thm_GlobalTheory_T_exists_point_thetaPullbacks_isUnit
import Theorems.hex_76.hex_13.Thm_GlobalTheory_T_exists_section_boxProduct_div_generator
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.SimilDet
namespace GlobalTheory.SimilDet
theorem _root_.solution : Out.Laws → ∀ (K : Type) [Field K] [IsAlgClosed K] (x : KeyIn K) (m : ℕ) (al : Matrix (Fin 4) (Fin 4) ℤ) (b : Fin (m ^ x.P.g) → RR x m), (m : K) ≠ 0 → al.transpose * al = (m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) → IsBasis x b → ∃ lam, IsSquareDeterminantComparison x m al b lam := by
  intro laws K _ _ x m al b hm hal hb
  classical
  have hm0 : m ≠ 0 := fun h => hm (by rw [h, Nat.cast_zero])
  have hL := x.P.isLB
  obtain ⟨ξ, hξ, hk⟩ := GlobalTheory.T.exists_enum_ker_transpose_similitude_points laws K x m al hm hal
  obtain ⟨mu, hmu, hmuv⟩ := GlobalTheory.T.exists_normalised_iso_pullback_mul_by_m laws K x m
  choose w hw using fun I => GlobalTheory.SimilPull.exists_gen_similitude_pull laws K x m al (ξ I) hal (hk I)
  choose rho hrho using fun I => GlobalTheory.T.exists_normalising_unit_similitude_origin K x m al (ξ I) mu (w I) hm0 hal (hk I) hmu (hw I)
  choose s hs using fun I => GlobalTheory.T.exists_section_boxProduct_div_generator _ _ x.P.L hL (Fin 4) (Fin 4) _ _ (m : ℤ) x.th (w I) (hw I)
  choose Q hQ using fun I => GlobalTheory.T.boxProducts_basis_span_powObj_sections K x m _ b hb 4 (s I)
  have hdet : (Matrix.of Q).det ≠ 0 := by
    intro h0
    obtain ⟨c, hc, hcQ⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    obtain ⟨I₀, -⟩ := Function.ne_iff.1 hc
    refine hc ?_
    let S : Over (Sp K) := 𝟙_ _
    let T := Out.powObj x.P.A 4
    haveI : IsIntegral S.left := inferInstanceAs (IsIntegral (Spec (CommRingCat.of K)))
    haveI : Subsingleton S.left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
    let p : S.left := IsLocalRing.closedPoint K
    choose J hJ using fun χ : S.left ⟶ x.P.A.left => exists_chart hL (χ p)
    replace hJ : Good x.P.L p J := hJ
    let ev : Γ(S.left, ⊤) →+* S.left.presheaf.stalk p := (S.left.presheaf.germ ⊤ p trivial).hom
    have hev : ∀ (y : S ⟶ T) a, gs (y.left ≫ T.hom) p ⊤ a = ev a := fun y a => by
      rw [Over.w y]
      exact gs_eq (𝟙 S.left) p ⊤ trivial a
    let κ : K →+* S.left.presheaf.stalk p := ev.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
    choose a ha using fun I v => exists_transl_ratio laws x m al (ξ I₀) (ξ I) (w I₀) (w I) (hw I₀) (hw I) v
    let u : (Fin 4 → Fin (m ^ x.P.g)) → (S ⟶ T) → (S.left.presheaf.stalk p)ˣ := fun I y =>
      val (w I₀) y.left p J * (val (w I) y.left p J)⁻¹
    have hu : ∀ I (v : ker x al) (y : S ⟶ T), (u I (v.1 * y)).val = ev (a I v) * (u I y).val := fun I v y => by
      have := ha I v _ y.left p J hJ
      rw [hev, ← Over.comp_left, pt_tr] at this
      rw [← this, ← Units.val_mul, inv_mul_cancel_right]
    let χ : (Fin 4 → Fin (m ^ x.P.g)) → ker x al →* S.left.presheaf.stalk p := fun I =>
      { toFun := fun v => ev (a I v)
        map_one' := by
          have := hu I 1 1
          rw [Submonoid.coe_one, _root_.one_mul] at this
          exact (Units.mul_left_inj (u I 1)).1 (this.symm.trans (_root_.one_mul _).symm)
        map_mul' := fun v v' => by
          have := hu I (v * v') 1
          rw [Submonoid.coe_mul, _root_.mul_assoc, hu, hu, ← _root_.mul_assoc] at this
          exact ((Units.mul_left_inj (u I 1)).1 this).symm }
    have hχ : Function.Injective χ := fun I I' h => by
      by_contra hne
      obtain ⟨r, hr⟩ := hξ I I' hne p
      have e := GlobalTheory.T.eq_of_similitudeIso_quotient_kernel_invariant laws K x m al (ξ I) (ξ I') (w I) (w I') hm hal (hw I) (hw I') (fun v hv Z r z J hJ => by
        have e₁ : a I ⟨v, hv⟩ = a I' ⟨v, hv⟩ := fn_ext (X := S.left) fun y _ => by
          obtain rfl : y = p := Subsingleton.elim _ _
          exact (gs_eq (𝟙 S.left) p ⊤ trivial _).trans ((DFunLike.congr_fun h ⟨v, hv⟩).trans
            (gs_eq (𝟙 S.left) p ⊤ trivial _).symm)
        have e₂ := Units.ext ((ha I ⟨v, hv⟩ Z r z J hJ).trans (e₁ ▸ (ha I' ⟨v, hv⟩ Z r z J hJ).symm))
        have alg : ∀ {U : Type} [CommGroup U] (A B B' C D D' : U),
            A * B⁻¹ * (C * D⁻¹)⁻¹ = A * B'⁻¹ * (C * D'⁻¹)⁻¹ → B * D' = B' * D := fun A B B' C D D' h => by
          rw [mul_inv, mul_inv, inv_inv, inv_inv, _root_.mul_assoc, _root_.mul_assoc, mul_right_inj, mul_left_comm,
            mul_left_comm B'⁻¹, mul_right_inj, inv_mul_eq_iff_eq_mul] at h
          rw [h, mul_left_comm B', mul_inv_cancel_left]
        exact alg _ _ _ _ _ _ e₂)
      exact hr (by rw [e])
    let θ : (Fin 4 → Fin (m ^ x.P.g)) → (S ⟶ T) → S.left.presheaf.stalk p := fun I y =>
      ∏ r, gs (y.left ≫ (alMap x al r (ξ I r)).left) p _ (x.th.f (J (y.left ≫ (alMap x al r (ξ I r)).left)))
    refine eq_zero_of_eigen κ χ hχ (fun v y => v.1 * y) (fun I y => θ I y * (u I y).val) (fun I v y => ?_)
      (fun I => ?_) c (fun y => ?_)
    · have e : θ I (v.1 * y) = θ I y := Finset.prod_congr rfl fun r _ =>
        congrArg (fun ψ : S.left ⟶ x.P.A.left => gs ψ p _ (x.th.f (J ψ))) (by
          rw [← Over.comp_left, ← Over.comp_left, ← pt_tr, Category.assoc, tr_alMap])
      simp only [hu, e]
      exact mul_left_comm _ _ _
    · obtain ⟨y, hy⟩ := GlobalTheory.T.exists_point_thetaPullbacks_isUnit laws K x m al (ξ I) hm hal
      exact ⟨y, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun r _ => (hy p J hJ r).ne_zero) (Units.ne_zero _)⟩
    · have e : ∀ I, θ I y * (u I y).val = (val (w I₀) y.left p J).val * ∑ I', κ (Q I I') *
          ∏ c, gs (y.left ≫ (Out.powPr x.P.A c).left) p _ ((b (I' c)).f (J (y.left ≫ (Out.powPr x.P.A c).left))) :=
        fun I => by
        have e₁ : θ I y = _ := hs I _ y.left p J hJ
        rw [e₁, hQ I _ y.left p J hJ, mul_right_comm, ← Units.val_mul, mul_comm (val (w I) y.left p J),
          inv_mul_cancel_right]
        refine congrArg _ (Finset.sum_congr rfl fun I' _ => ?_)
        rw [gs_cst, hev]
        rfl
      simp only [e, mul_left_comm _ (val (w I₀) y.left p J).val, ← Finset.mul_sum]
      refine mul_eq_zero_of_right _ ?_
      simp only [Finset.mul_sum, ← _root_.mul_assoc, ← map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun I' _ => ?_
      rw [← Finset.sum_mul, ← map_sum, show ∑ I, c I * Q I I' = 0 from congrFun hcQ I', map_zero, zero_mul]
  refine ⟨Units.mk0 _ hdet ^ (2 * m ^ 2) * ∏ I, rho I ^ 2, ξ, mu, w, Matrix.of Q, rho, hξ, hk, hmu, hw,
    fun p J hJ => ⟨hmuv p J hJ, fun I => hrho I p J hJ⟩, fun I y J hJ => ?_, by simp⟩
  have e := hs I _ (𝟙 _) y J hJ
  rw [hQ I _ (𝟙 _) y J hJ] at e
  have i : ∀ (f : ∀ j, Γ(x.P.A.left, x.P.L.U j)) (ψ : (Out.powObj x.P.A 4).left ⟶ x.P.A.left),
      gs (𝟙 _ ≫ ψ) y _ (f (J (𝟙 _ ≫ ψ))) = gs ψ y _ (f (J ψ)) := fun f ψ => by rw [Category.id_comp]
  exact (Finset.prod_congr rfl fun r _ => (i _ _).symm).trans (e.trans (congrArg _ (Finset.sum_congr rfl fun I' _ =>
    congrArg _ (Finset.prod_congr rfl fun c _ => i (b (I' c)).f _))))
end GlobalTheory.SimilDet
