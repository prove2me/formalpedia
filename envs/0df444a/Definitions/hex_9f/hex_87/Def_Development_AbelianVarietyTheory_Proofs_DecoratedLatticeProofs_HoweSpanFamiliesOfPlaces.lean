-- Prove2me | Definitions.hex_9f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HoweSpanFamiliesOfPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HoweSpanFamiliesOfPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:27:01.085487+00:00
-- url     : https://prove2.me/theorems/9f872c8a-bfe2-560b-92e7-1e6399df3dbf
-- title:
--   Howe Span Families Of Places
-- statement:
--   Definitions and structural lemmas for Howe Span Families Of Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HoweSpanFamiliesOfPlaces.lean

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_ac.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSubstitutionIdentitiesStatement
import Definitions.hex_00.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HoweDualityUnitarySubstitutionSpanUnitStatement
import Definitions.hex_f7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSpanTprodOfCommuteAtEachPlaceStatement
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPiTensorMvPolynomialEquivBlocksStatement
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeylDeterminantTwistTensorFiniteDimensionalStablStatement
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_72.hex_0c.Thm_GlobalTheory_T_exists_piTensorMvPolynomialEquiv_blocks
import Theorems.hex_a4.hex_70.Thm_GlobalTheory_T_fockSubstitution_identities
import Theorems.hex_68.hex_c7.Thm_GlobalTheory_T_howeDualityUnitarySubstitutionSpan_unit
import Theorems.hex_ad.hex_4a.Thm_GlobalTheory_T_mem_span_tprod_of_commute_at_each_place
import Theorems.hex_78.hex_0e.Thm_GlobalTheory_T_weylDeterminantTwistTensor_finiteDimensional_stable
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.GLDuality.pieceRep_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.KJInf.HoweDualityMaps
variable {ι : Type} {a b : ℕ}
def jY (a : ℕ) (τ : ι) : PY Unit a →ₐ[ℂ] PY ι a := rename fun x => (τ, x.2)
def jZ (a b : ℕ) (τ : ι) : FP Unit a b →ₐ[ℂ] FP ι a b := rename fun x => (τ, x.2)
theorem lft_jY (g : ι → Matrix (Fin a) (Fin a) ℂ) (τ : ι) (F : PY Unit a) :
    lft g (jY a τ F) = jY a τ (lft (fun _ => g τ) F) := by
  have : (lft g).comp (jY a τ) = (jY a τ).comp (lft (fun _ : Unit => g τ)) := by
    apply MvPolynomial.algHom_ext; intro v
    simp [lft, jY, aeval_X, rename_X, map_sum, map_mul, rename_C]
  exact DFunLike.congr_fun this F
theorem mvZ_jZ (g : ι → Matrix (Fin a) (Fin a) ℂ) (h : ι → Matrix (Fin b) (Fin b) ℂ) (τ : ι) (P : FP Unit a b) :
    mvZ g h (jZ a b τ P) = jZ a b τ (mvZ (fun _ => g τ) (fun _ => h τ) P) := by
  have : (mvZ g h).comp (jZ a b τ) = (jZ a b τ).comp (mvZ (fun _ : Unit => g τ) (fun _ => h τ)) := by
    apply MvPolynomial.algHom_ext; intro v
    simp [mvZ, jZ, aeval_X, rename_X, map_sum, map_mul, rename_C]
  exact DFunLike.congr_fun this P
theorem subY_jY (hab : a ≤ b) (y' : ι → Matrix (Fin b) (Fin b) ℂ) (τ : ι) (F : PY Unit a) :
    subY hab y' (jY a τ F) = jZ a b τ (subY hab (fun _ => y' τ) F) := by
  have : (subY hab y').comp (jY a τ) = (jZ a b τ).comp (subY hab (fun _ : Unit => y' τ)) := by
    apply MvPolynomial.algHom_ext; intro v
    simp [subY, jZ, jY, aeval_X, rename_X, map_sum, map_mul, rename_C]
  exact DFunLike.congr_fun this F
theorem tenU (ι σ : Type) [Fintype ι] [DecidableEq ι] :
    ∃ e : PiTensorProduct ℂ (fun _ : ι => MvPolynomial (Unit × σ) ℂ) ≃ₗ[ℂ] MvPolynomial (ι × σ) ℂ,
      (∀ f, e (PiTensorProduct.tprod ℂ f) = ∏ τ, rename (fun x : Unit × σ => (τ, x.2)) (f τ)) ∧
      ∀ U : ι → Submodule ℂ (MvPolynomial (Unit × σ) ℂ),
        Function.Injective (e.toLinearMap ∘ₗ PiTensorProduct.map fun τ => (U τ).subtype) ∧
        LinearMap.range (e.toLinearMap ∘ₗ PiTensorProduct.map fun τ => (U τ).subtype) =
          Submodule.span ℂ {p | ∃ f : ι → MvPolynomial (Unit × σ) ℂ, (∀ τ, f τ ∈ U τ) ∧
            p = ∏ τ, rename (fun x : Unit × σ => (τ, x.2)) (f τ)} := by
  obtain ⟨e0, h1, h2⟩ := GlobalTheory.T.exists_piTensorMvPolynomialEquiv_blocks ι (Unit × σ)
  let r : MvPolynomial (ι × Unit × σ) ℂ ≃ₐ[ℂ] MvPolynomial (ι × σ) ℂ :=
    renameEquiv ℂ (Equiv.prodCongr (Equiv.refl ι) (Equiv.uniqueProd σ Unit))
  have hr : ∀ τ (p : MvPolynomial (Unit × σ) ℂ), r (rename (Prod.mk τ) p) = rename (fun x : Unit × σ => (τ, x.2)) p := by
    intro τ p
    simp only [r, renameEquiv_apply, rename_rename]
    rfl
  refine ⟨e0.trans r.toLinearEquiv, ?_, ?_⟩
  · intro f
    simp only [LinearEquiv.trans_apply, h1, AlgEquiv.toLinearEquiv_apply, map_prod, hr]
  · intro U
    obtain ⟨hi, hran⟩ := h2 U
    have hc : (e0.trans r.toLinearEquiv).toLinearMap ∘ₗ (PiTensorProduct.map fun τ => (U τ).subtype) =
        r.toLinearEquiv.toLinearMap ∘ₗ (e0.toLinearMap ∘ₗ PiTensorProduct.map fun τ => (U τ).subtype) := rfl
    rw [hc]
    refine ⟨r.toLinearEquiv.injective.comp hi, ?_⟩
    rw [LinearMap.range_comp, hran, Submodule.map_span]
    congr 1
    ext p
    constructor
    · rintro ⟨q, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, by simp only [LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply, map_prod, hr]⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨_, ⟨f, hf, rfl⟩, by simp only [LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply, map_prod, hr]⟩
theorem mem_vn_unit (l : DomWeight a) (n : ℕ) (F : PY Unit a) :
    F ∈ Vn (fun _ : Unit => l) (fun _ => n) ↔
      ∃ f ∈ delSq ℂ a l, F = rename (Prod.mk ()) f * frDet ℂ a () ^ n := by
  have hS : {p | ∃ f : Unit → MvPolynomial (Fin a × Fin a) ℂ, (∀ τ, f τ ∈ delSq ℂ a l) ∧ p = ten f} =
      (rename (Prod.mk () : Fin a × Fin a → Unit × Fin a × Fin a) : _ →ₐ[ℂ] PY Unit a).toLinearMap '' (delSq ℂ a l : Set _) := by
    ext p
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f (), hf (), by simp [ten]⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨fun _ => f, fun _ => hf, by simp [ten]⟩
  have hC : CSpan (fun _ : Unit => l) = (delSq ℂ a l).map (rename (Prod.mk () : Fin a × Fin a → Unit × Fin a × Fin a) : _ →ₐ[ℂ] PY Unit a).toLinearMap := by
    rw [CSpan, hS, Submodule.span_image, Submodule.span_eq]
  simp only [Vn, hC, Submodule.mem_map]
  constructor
  · rintro ⟨G, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨f, hf, by simp⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨_, ⟨f, hf, rfl⟩, by simp⟩
theorem span_jY [Fintype ι] (lam : ι → DomWeight a) (n : ι → ℕ) :
    Submodule.span ℂ {p | ∃ f : ι → PY Unit a, (∀ τ, f τ ∈ Vn (fun _ : Unit => lam τ) (fun _ => n τ)) ∧
      p = ∏ τ, rename (fun x : Unit × Fin a × Fin a => (τ, x.2)) (f τ)} = Vn lam n := by
  have hj : ∀ (τ : ι) (f : MvPolynomial (Fin a × Fin a) ℂ),
      rename (fun x : Unit × Fin a × Fin a => (τ, x.2)) (rename (Prod.mk ()) f) = rename (Prod.mk τ) f := by
    intro τ f; rw [rename_rename]; rfl
  have hd : ∀ τ : ι, rename (fun x : Unit × Fin a × Fin a => (τ, x.2)) (frDet ℂ a ()) = frDet ℂ a τ := by
    intro τ; simp only [frDet]; rw [AlgHom.map_det]; congr 1; ext i j; simp [rename_X]
  rw [Vn, CSpan, Submodule.map_span]
  congr 1
  ext p
  constructor
  · rintro ⟨F, hF, rfl⟩
    choose f hf hF using fun τ => (mem_vn_unit (lam τ) (n τ) (F τ)).1 (hF τ)
    refine ⟨ten f, ⟨f, hf, rfl⟩, ?_⟩
    simp [hF, map_mul, map_pow, hj, hd, ten, Finset.prod_mul_distrib]
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨fun τ => rename (Prod.mk ()) (f τ) * frDet ℂ a () ^ n τ,
      fun τ => (mem_vn_unit _ _ _).2 ⟨f τ, hf τ, rfl⟩, ?_⟩
    simp [map_mul, map_pow, hj, hd, ten, Finset.prod_mul_distrib]
theorem lftMap [Fintype ι] [DecidableEq ι] (eY : PiTensorProduct ℂ (fun _ : ι => PY Unit a) ≃ₗ[ℂ] PY ι a)
    (hY1 : ∀ f, eY (PiTensorProduct.tprod ℂ f) = ∏ τ, jY a τ (f τ)) (V : ι → Submodule ℂ (PY Unit a))
    (hV : ∀ τ k, ∀ F ∈ V τ, lft (fun _ : Unit => k) F ∈ V τ) (τ : ι) (k : Matrix (Fin a) (Fin a) ℂ) :
    eY.toLinearMap ∘ₗ PiTensorProduct.map (fun σ => (V σ).subtype) ∘ₗ
      PiTensorProduct.map (Function.update (fun σ => (LinearMap.id : V σ →ₗ[ℂ] V σ)) τ
        ((lft (fun _ : Unit => k)).toLinearMap.restrict (fun F hF => hV τ k F hF))) =
    (lft (Function.update 1 τ k)).toLinearMap ∘ₗ eY.toLinearMap ∘ₗ PiTensorProduct.map (fun σ => (V σ).subtype) := by
  apply PiTensorProduct.ext; apply MultilinearMap.ext; intro f
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
    PiTensorProduct.map_tprod, LinearEquiv.coe_coe, hY1, AlgHom.toLinearMap_apply, map_prod, lft_jY]
  apply Finset.prod_congr rfl; intro σ _
  by_cases h : σ = τ
  · subst h; simp [LinearMap.restrict_apply]; rfl
  · simp [Function.update_of_ne h, (GlobalTheory.T.fockSubstitution_identities Unit a a le_rfl).2.2.2.2.1]
theorem mvZMap [Fintype ι] [DecidableEq ι] (hab : a ≤ b) (eZ : PiTensorProduct ℂ (fun _ : ι => FP Unit a b) ≃ₗ[ℂ] FP ι a b)
    (hZ1 : ∀ f, eZ (PiTensorProduct.tprod ℂ f) = ∏ τ, jZ a b τ (f τ)) (τ : ι) (k : Matrix (Fin a) (Fin a) ℂ) :
    eZ.toLinearMap ∘ₗ PiTensorProduct.map (Function.update (fun σ => (LinearMap.id : FP Unit a b →ₗ[ℂ] FP Unit a b)) τ
        (mvZ (fun _ : Unit => k) (fun _ => 1)).toLinearMap) =
    (mvZ (Function.update 1 τ k) (fun _ => 1)).toLinearMap ∘ₗ eZ.toLinearMap := by
  apply PiTensorProduct.ext; apply MultilinearMap.ext; intro f
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
    PiTensorProduct.map_tprod, LinearEquiv.coe_coe, hZ1, AlgHom.toLinearMap_apply, map_prod, mvZ_jZ]
  apply Finset.prod_congr rfl; intro σ _
  by_cases h : σ = τ
  · subst h; simp
  · simp [Function.update_of_ne h, (GlobalTheory.T.fockSubstitution_identities Unit a b hab).2.2.1]
def RepMaps {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [Fintype ι] (hab : a ≤ b)
    (Φ : A →ₗ[ℂ] PY ι a) (eZ : B ≃ₗ[ℂ] FP ι a b) : Submodule ℂ (A →ₗ[ℂ] B) where
  carrier := {T | ∃ (m : ℕ) (y' : Fin m → ι → Matrix (Fin b) (Fin b) ℂ) (s : Fin m → ℂ),
    (∀ j, IsInv (y' j)) ∧ ∀ v, eZ (T v) = ∑ j, s j • subY hab (y' j) (Φ v)}
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun v => by simp⟩
  add_mem' := by
    rintro T1 T2 ⟨m1, y1, s1, i1, h1⟩ ⟨m2, y2, s2, i2, h2⟩
    refine ⟨m1 + m2, Fin.append y1 y2, Fin.append s1 s2, ?_, ?_⟩
    · intro j; refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [i1, i2]
    · intro v; simp [Fin.sum_univ_add, h1, h2]
  smul_mem' := by
    rintro c T ⟨m, y, s, i, h⟩
    refine ⟨m, y, fun j => c * s j, i, fun v => ?_⟩
    simp [h, Finset.smul_sum, mul_smul]
theorem pure_rep [Fintype ι] [DecidableEq ι] (hab : a ≤ b) (ha : 0 < a) (lam : ι → DomWeight a) (n : ι → ℕ)
    (eY : PiTensorProduct ℂ (fun _ : ι => PY Unit a) ≃ₗ[ℂ] PY ι a)
    (hY1 : ∀ f, eY (PiTensorProduct.tprod ℂ f) = ∏ τ, jY a τ (f τ))
    (eZ : PiTensorProduct ℂ (fun _ : ι => FP Unit a b) ≃ₗ[ℂ] FP ι a b)
    (hZ1 : ∀ f, eZ (PiTensorProduct.tprod ℂ f) = ∏ τ, jZ a b τ (f τ))
    (hV : ∀ τ k, ∀ F ∈ Vn (fun _ : Unit => lam τ) (fun _ => n τ), lft (fun _ : Unit => k) F ∈ Vn (fun _ : Unit => lam τ) (fun _ => n τ))
    (t : ∀ τ, Vn (fun _ : Unit => lam τ) (fun _ => n τ) →ₗ[ℂ] FP Unit a b)
    (ht : ∀ τ, ∀ k ∈ Matrix.unitaryGroup (Fin a) ℂ,
      t τ ∘ₗ (lft (fun _ : Unit => k)).toLinearMap.restrict (fun F hF => hV τ k F hF) =
        (mvZ (fun _ : Unit => k) (fun _ => 1)).toLinearMap ∘ₗ t τ) :
    PiTensorProduct.map t ∈ RepMaps hab
      (eY.toLinearMap ∘ₗ PiTensorProduct.map (fun τ => (Vn (fun _ : Unit => lam τ) (fun _ => n τ)).subtype)) eZ := by
  have hext : ∀ τ, ∃ T : PY Unit a →ₗ[ℂ] FP Unit a b, T ∘ₗ (Vn (fun _ : Unit => lam τ) (fun _ => n τ)).subtype = t τ :=
    fun τ => LinearMap.exists_extend (t τ)
  choose T hT using hext
  have hH : ∀ τ, ∃ (m : ℕ) (y' : Fin m → Unit → Matrix (Fin b) (Fin b) ℂ) (s : Fin m → ℂ), (∀ j, IsInv (y' j)) ∧
      ∀ F ∈ Vn (fun _ : Unit => lam τ) (fun _ => n τ), T τ F = ∑ j, s j • subY hab (y' j) F := by
    intro τ
    refine GlobalTheory.T.howeDualityUnitarySubstitutionSpan_unit a b hab ha (fun _ => lam τ) (fun _ => n τ) (T τ) ?_
    intro k hk F hF
    have hk' : k = fun _ => k () := funext fun u => by cases u; rfl
    have e1 : T τ (lft k F) = t τ ((lft (fun _ : Unit => k ())).toLinearMap.restrict (fun F hF => hV τ (k ()) F hF) ⟨F, hF⟩) := by
      rw [← hT τ, hk']; rfl
    have e2 : T τ F = t τ ⟨F, hF⟩ := by rw [← hT τ]; rfl
    rw [e1, e2, hk']
    exact LinearMap.congr_fun (ht τ (k ()) (hk ())) ⟨F, hF⟩
  choose m y' s hinv hrep using hH
  let eC := Fintype.equivFin (∀ τ, Fin (m τ))
  refine ⟨Fintype.card (∀ τ, Fin (m τ)), fun i τ => y' τ (eC.symm i τ) (), fun i => ∏ τ, s τ (eC.symm i τ), ?_, ?_⟩
  · intro i τ; exact hinv τ _ ()
  · intro v
    suffices H : eZ.toLinearMap ∘ₗ PiTensorProduct.map t = ∑ i, (∏ τ, s τ (eC.symm i τ)) •
        ((subY hab (fun τ => y' τ (eC.symm i τ) ())).toLinearMap ∘ₗ eY.toLinearMap ∘ₗ
          PiTensorProduct.map (fun τ => (Vn (fun _ : Unit => lam τ) (fun _ => n τ)).subtype)) by
      have := LinearMap.congr_fun H v
      simpa using this
    apply PiTensorProduct.ext; apply MultilinearMap.ext; intro f
    have hy : ∀ τ j, (fun _ : Unit => y' τ j ()) = y' τ j := fun τ j => funext fun u => by cases u; rfl
    have ht' : ∀ τ, t τ (f τ) = ∑ j, s τ j • subY hab (y' τ j) (f τ : PY Unit a) := by
      intro τ; rw [← hT τ]; exact hrep τ _ (f τ).2
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      PiTensorProduct.map_tprod, LinearEquiv.coe_coe, hY1, hZ1, LinearMap.sum_apply,
      LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_prod, subY_jY, ht', map_sum, map_smul, hy,
      Submodule.coe_subtype]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, ← Equiv.sum_comp eC.symm]
    apply Finset.sum_congr rfl; intro i _
    simp only [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
end GlobalTheory.KJInf.HoweDualityMaps
open GlobalTheory.KJInf.HoweDualityMaps in

theorem GlobalTheory.KJInf.howeSpan_all : ∀ (ι : Type) [Fintype ι], HoweSpan ι := by
  intro ι _ a b hab ha lam n Q hQ
  classical
  obtain ⟨eY, hY1, hY2⟩ := tenU ι (Fin a × Fin a)
  obtain ⟨eZ, hZ1, -⟩ := tenU ι (Fin b × Fin a)
  have hY1' : ∀ f, eY (PiTensorProduct.tprod ℂ f) = ∏ τ, jY a τ (f τ) := hY1
  have hZ1' : ∀ f, eZ (PiTensorProduct.tprod ℂ f) = ∏ τ, jZ a b τ (f τ) := hZ1
  let V : ι → Submodule ℂ (PY Unit a) := fun τ => Vn (fun _ : Unit => lam τ) (fun _ => n τ)
  have hV : ∀ τ k, ∀ F ∈ V τ, lft (fun _ : Unit => k) F ∈ V τ := fun τ k F hF =>
    (GlobalTheory.T.weylDeterminantTwistTensor_finiteDimensional_stable Unit a (fun _ => lam τ) (fun _ => n τ)).2 (fun _ => k) F hF
  haveI : ∀ τ, FiniteDimensional ℂ (V τ) := fun τ => (GlobalTheory.T.weylDeterminantTwistTensor_finiteDimensional_stable Unit a (fun _ => lam τ) (fun _ => n τ)).1
  let ΦY := eY.toLinearMap ∘ₗ PiTensorProduct.map (fun τ => (V τ).subtype)
  have hrange : LinearMap.range ΦY = Vn lam n := by
    rw [(hY2 V).2]; exact span_jY lam n
  let Q' := eZ.symm.toLinearMap ∘ₗ Q ∘ₗ ΦY
  let R : ∀ τ, Set ((V τ →ₗ[ℂ] V τ) × (FP Unit a b →ₗ[ℂ] FP Unit a b)) := fun τ =>
    {p | ∃ k ∈ Matrix.unitaryGroup (Fin a) ℂ, p = ((lft (fun _ : Unit => k)).toLinearMap.restrict
      (fun F hF => hV τ k F hF), (mvZ (fun _ : Unit => k) (fun _ => 1)).toLinearMap)}
  have hcomm : ∀ τ, ∀ p ∈ R τ, Q' ∘ₗ PiTensorProduct.map (Function.update (fun σ => (LinearMap.id : V σ →ₗ[ℂ] V σ)) τ p.1) =
      PiTensorProduct.map (Function.update (fun σ => (LinearMap.id : FP Unit a b →ₗ[ℂ] FP Unit a b)) τ p.2) ∘ₗ Q' := by
    rintro τ _ ⟨k, hk, rfl⟩
    have hU : IsUni (Function.update (1 : ι → Matrix (Fin a) (Fin a) ℂ) τ k) := by
      intro σ
      by_cases h : σ = τ
      · subst h; simpa using hk
      · simp only [Function.update_of_ne h, Pi.one_apply]; exact one_mem _
    apply LinearMap.ext; intro v
    apply eZ.injective
    have h1 := LinearMap.congr_fun (lftMap eY hY1' V hV τ k) v
    have h2 := LinearMap.congr_fun (mvZMap hab eZ hZ1' τ k) (Q' v)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply] at h1 h2
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, Q', ΦY, LinearEquiv.apply_symm_apply] at h2 ⊢
    rw [h2, h1]
    exact hQ _ hU _ (hrange ▸ LinearMap.mem_range_self ΦY v)
  have hsp := GlobalTheory.T.mem_span_tprod_of_commute_at_each_place ι (fun τ => V τ) (fun _ => FP Unit a b) R Q' hcomm
  have hle : Submodule.span ℂ {T | ∃ t : ∀ τ, V τ →ₗ[ℂ] FP Unit a b, (∀ τ, ∀ p ∈ R τ, t τ ∘ₗ p.1 = p.2 ∘ₗ t τ) ∧
      T = PiTensorProduct.map t} ≤ RepMaps hab ΦY eZ := by
    rw [Submodule.span_le]
    rintro T ⟨t, ht, rfl⟩
    exact pure_rep hab ha lam n eY hY1' eZ hZ1' hV t (fun τ k hk => ht τ _ ⟨k, hk, rfl⟩)
  obtain ⟨m, y', s, hinv, hrep⟩ := hle hsp
  refine ⟨m, y', s, hinv, ?_⟩
  intro F hF
  rw [← hrange] at hF
  obtain ⟨v, rfl⟩ := hF
  have := hrep v
  simpa [Q'] using this
example : ∀ (ι : Type) [Fintype ι], HoweSpan ι := GlobalTheory.KJInf.howeSpan_all


