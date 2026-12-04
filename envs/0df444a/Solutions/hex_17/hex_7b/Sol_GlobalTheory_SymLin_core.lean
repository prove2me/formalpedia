-- Prove2me | solution 1 for GlobalTheory.SymLin.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:46:53.414074+00:00
-- url     : https://prove2.me/submissions/12c78fa8-a4dc-41a3-be4d-2d76e999be2e

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_43.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricLinearisationSquareDiagonalBundle
import Theorems.hex_38.hex_b1.Thm_GlobalTheory_SymLin_pl_pl
import Theorems.hex_79.hex_63.Thm_GlobalTheory_SymLin_pl_id
import Theorems.hex_01.hex_d2.Thm_GlobalTheory_SymLin_pl_uv
import Theorems.hex_3a.hex_9c.Thm_GlobalTheory_SymLin_rep_vals
import Theorems.hex_63.hex_9a.Thm_GlobalTheory_SymLin_Rep_form
import Theorems.hex_b2.hex_33.Thm_GlobalTheory_SymLin_Rep_mul
import Theorems.hex_9c.hex_57.Thm_GlobalTheory_SymLin_Rep_zero
import Theorems.hex_74.hex_c5.Thm_GlobalTheory_SymLin_tr_tr
import Theorems.hex_33.hex_74.Thm_GlobalTheory_SymLin_tr_one
import Theorems.hex_1c.hex_b7.Thm_P2M_GlobalTheory_SymLin_comp_inv__2e46f1b3b018
import Theorems.hex_ba.hex_29.Thm_GlobalTheory_SymLin_tr_inv
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.SymLin
open FreeAbelianGroup GlobalTheory.CechPic
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]
namespace GlobalTheory.SymLin
theorem _root_.solution (hG : Out.GlobalFnsSt) (hA : IsAbelianScheme A) {M : LB A.left} (hM : M.IsLB)
    (H : ∀ T : Over S,
      (∀ x y : T ⟶ A, y * y = 1 → pull (y * x).left (cls _ hM) = pull x.left (cls _ hM) + pull y.left (cls _ hM)) ∧
      (∀ y : T ⟶ A, y * y = 1 → pull y.left (cls _ hM) + pull y.left (cls _ hM) = 0) ∧
      ∀ x : T ⟶ A, pull (x⁻¹).left (cls _ hM) = pull x.left (cls _ hM))
    {κ : Type} (h : κ → (𝟙_ (Over S) ⟶ A)) (hh : ∀ i, h i * h i = 1) :
    ∃ (v : κ → Vals M A.left) (j : Vals M A.left) (a : κ → Γ(S, ⊤)ˣ),
      (∀ i, Rep M (of (𝟙 _) + of (𝟙 _) - of (tr (h i)).left - of (tr (h i)).left) (v i)) ∧
      Rep M (of (𝟙 _) + of (𝟙 _) - of (GrpObj.inv : A ⟶ A).left - of (GrpObj.inv : A ⟶ A).left) j ∧
      (∀ i, v i * pl (tr (h i)).left (v i) = pl A.hom (uv M S (a i))) ∧
      (∀ i k, v i * pl (tr (h i)).left (v k) = v k * pl (tr (h k)).left (v i)) ∧
      ∀ i, v i * pl (tr (h i)).left j = j * pl (GrpObj.inv : A ⟶ A).left (v i) := by
  have ex : ∀ {Y : Scheme.{0}} {K : Type} [Fintype K] (φ : K → (Y ⟶ A.left)) (ε : K → ℤ),
      ∑ k, ε k • pull (φ k) (cls M hM) = 0 → ∃ f, Rep M (∑ k, ε k • of (φ k)) f := fun φ ε e => by
    obtain ⟨t, ht⟩ := (cls_eq_zero_iff (LB.isLB_linComb hM φ ε)).1 ((cls_linComb hM φ ε _).trans e)
    exact ⟨_, rep_vals ht⟩
  have base : ∀ f, Rep M 0 f → ∃ b : Γ(S, ⊤)ˣ, f = pl A.hom (uv M S b) := fun f hf => by
    obtain ⟨a, rfl⟩ := hf.zero hM
    let e := RingEquiv.ofBijective _ (hG S A hA)
    refine ⟨Units.map e.symm.toRingHom.toMonoidHom a, ?_⟩
    rw [pl_uv]
    exact congrArg _ (Units.ext (e.apply_symm_apply a.val).symm)
  have cst : ∀ f, Rep M 0 f → ∀ x : A ⟶ A, pl x.left f = f := fun f hf x => by
    obtain ⟨b, rfl⟩ := base f hf
    rw [pl_pl, Over.w]
  have pp : ∀ (x y : A ⟶ A) (f : Vals M A.left), pl x.left (pl y.left f) = pl (x ≫ y).left f := fun x y f => pl_pl _ _ _
  have h2 : ∀ i, (toUnit A ≫ h i) * (toUnit A ≫ h i) = 1 := fun i => by rw [← MonObj.comp_mul, hh, MonObj.comp_one]
  have tt : ∀ i, tr (h i) ≫ tr (h i) = 𝟙 A := fun i => by rw [tr_tr, hh, tr_one]
  have tc : ∀ i k, tr (h i) ≫ tr (h k) = tr (h k) ≫ tr (h i) := fun i k => by rw [tr_tr, tr_tr, mul_comm]
  have ii : (GrpObj.inv : A ⟶ A) ≫ GrpObj.inv = 𝟙 A := GrpObj.inv_comp_inv A
  choose ψ hψ using fun i => ex ![(𝟙 A : A ⟶ A).left, (tr (h i)).left, (toUnit A ≫ h i).left] ![1, -1, 1] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul, neg_smul]
    rw [(H A).1 _ _ (h2 i)]; abel)
  choose τ₀ hτ₀ using fun i => ex ![(h i).left, (h i).left] ![-1, -1] (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul]
    rw [← neg_add, (H _).2.1 _ (hh i), neg_zero])
  obtain ⟨j, hj⟩ := ex ![(𝟙 A : A ⟶ A).left, (GrpObj.inv : A ⟶ A).left] ![1, -1] (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul]
    rw [← (H A).2.2 (𝟙 A), ← comp_inv', Category.id_comp, add_neg_cancel])
  have rψ : ∀ i (x : A ⟶ A), Rep M (of x.left - of (x ≫ tr (h i)).left + of (toUnit A ≫ h i).left) (pl x.left (ψ i)) :=
    fun i x => ((hψ i).pull x.left).form (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul, neg_smul,
        map_add, map_neg, map_of_apply, ← Over.comp_left, Category.comp_id, comp_toUnit_assoc, sub_eq_add_neg])
  have rj : ∀ x : A ⟶ A, Rep M (of x.left - of (x ≫ GrpObj.inv).left) (pl x.left j) :=
    fun x => (hj.pull x.left).form (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
        map_add, map_neg, map_of_apply, ← Over.comp_left, Category.comp_id, sub_eq_add_neg])
  let τ : κ → Vals M A.left := fun i => pl (toUnit A).left (τ₀ i)
  have rτ : ∀ i, Rep M (-of (toUnit A ≫ h i).left - of (toUnit A ≫ h i).left) (τ i) :=
    fun i => ((hτ₀ i).pull (toUnit A).left).form (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
        map_add, map_neg, map_of_apply, ← Over.comp_left, sub_eq_add_neg])
  have cτ : ∀ i (x : A ⟶ A), pl x.left (τ i) = τ i := fun i x => by
    simp only [τ]
    rw [pl_pl, ← Over.comp_left, comp_toUnit]
  have p₁ : ∀ f : Vals M A.left, pl (𝟙 A : A ⟶ A).left f = f := fun f => pl_id f
  have rψ₁ := fun i => p₁ _ ▸ rψ i (𝟙 A)
  have rj₁ := p₁ _ ▸ rj (𝟙 A)
  simp only [Category.id_comp] at rψ₁ rj₁
  have rv : ∀ i, Rep M (of (𝟙 _) + of (𝟙 _) - of (tr (h i)).left - of (tr (h i)).left) (ψ i * ψ i * τ i) := fun i =>
    (((rψ₁ i).mul (rψ₁ i)).mul (rτ i)).form (by rw [Over.id_left]; abel)
  choose a ha using fun i => base _ (((rv i).mul (((rψ i (tr (h i))).mul (rψ i (tr (h i)))).mul (rτ i))).form (by
    rw [tt, Over.id_left]; abel))
  have α : ∀ i (x : A ⟶ A), pl x.left (ψ i * pl (tr (h i)).left (ψ i) * τ i) = ψ i * pl (tr (h i)).left (ψ i) * τ i :=
    fun i => cst _ ((((rψ₁ i).mul (rψ i (tr (h i)))).mul (rτ i)).form (by rw [tt]; abel))
  have E := fun {p q : Vals M A.left} (e : p = q) => congrArg Additive.ofMul e
  refine ⟨fun i => ψ i * ψ i * τ i, j * j, a, rv, (rj₁.mul rj₁).form (by rw [Over.id_left]; abel), fun i => ?_,
    fun i k => ?_, fun i => ?_⟩
  · rw [← ha, map_mul, map_mul, cτ]
  · have e := cst _ ((((rψ₁ i).mul (rψ k (tr (h i)))).mul ((rψ₁ k).mul (rψ i (tr (h k)))).inv).form (by
      rw [tc]; abel)) (tr (h i))
    have e' := α i (tr (h k))
    simp only [map_mul, map_inv, pp, cτ, tt, p₁, tc k i] at e e' ⊢
    have a₁ := E e; have a₂ := E e'
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv] at a₁ a₂ ⊢
    linear_combination (norm := abel) -a₁ - a₂
  · have e := cst _ ((((rψ₁ i).mul (rj (tr (h i)))).mul (rj₁.mul (rψ i GrpObj.inv)).inv).form (by
      rw [tr_inv (hh i)]; abel)) GrpObj.inv
    have e' := cst _ ((rj₁.mul (rj GrpObj.inv)).form (by rw [ii]; abel)) (tr (h i))
    simp only [map_mul, map_inv, pp, cτ, ii, p₁, tr_inv (hh i)] at e e' ⊢
    have a₁ := E e; have a₂ := E e'
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv] at a₁ a₂ ⊢
    linear_combination (norm := abel) a₂ - a₁
end GlobalTheory.SymLin
