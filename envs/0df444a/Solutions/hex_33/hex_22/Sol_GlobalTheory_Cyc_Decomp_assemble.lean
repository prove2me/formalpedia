-- Prove2me | solution 1 for GlobalTheory.Cyc.Decomp.assemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:09:02.99249+00:00
-- url     : https://prove2.me/submissions/e342f190-fdb9-4752-9d81-80276c238873

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeAlgebraMapOC
import Definitions.hex_b9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceAlmostOntoOfLevels
import Definitions.hex_4e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OcTensorCoeffActionMatrixMultiplicativeStatement
import Definitions.hex_c5.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompletionFrameOfMatrixFormStatement
import Definitions.hex_fe.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaFrobeniusInverseShiftStatement
import Definitions.hex_9d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KapIdemMemInCStatement
import Definitions.hex_e3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OcTensorCoeffBasisCoordsMemCyclotomicLevelOfPoweStatement
import Definitions.hex_f5.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtRho1OfMemIdealPowerStatement
import Definitions.hex_26.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoEquivariantStatement
import Definitions.hex_27.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankCountStatement
import Definitions.hex_12.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroupsStatement
import Definitions.hex_13.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimeEqMulPrimitiveRootSubOnePowStatement
import Definitions.hex_70.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAinfTensorLatticeSpecialisationStatement
import Definitions.hex_56.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearIteratePrimePowSubMemFiltrationStatement
import Definitions.hex_9f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionSubMemSpanPowSuccStatement
import Definitions.hex_7b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegralStatement
import Definitions.hex_a5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeSandwichAinfStatement
import Definitions.hex_5b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorPropertiesStatement
import Definitions.hex_4b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplexStatement
import Definitions.hex_38.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompletionFrameOfLattice
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2e.hex_40.Thm_GlobalTheory_Cyc_Decomp_norm_kap_le
import Theorems.hex_d9.hex_d3.Thm_GlobalTheory_T_decompletion_frame_of_matrix_form
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Decomp
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.Decomp
theorem _root_.solution (act : GQ l →* (PadicComplex l ≃+* PadicComplex l)) (χ : GQ l →* ℚ_[l]ˣ)
    (K LL : FinExt l) (m d f : ℕ) (M : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l))
    (A : ↥(OL LL) → Matrix (Fin d) (Fin d) (PadicComplex l))
    (o : Module.Basis (Fin f) ℤ_[l] ↥(OL LL)) (R N ι : Type) [CommRing R] [AddCommGroup N]
    [Module R N] [Fintype ι] (b : Module.Basis ι R N) (e : Fin d ≃ Fin f × ι) (α : ↥(OL LL) → R)
    (φ : R →+* OCO LL) (Ψ : N →+ (Fin d → PadicComplex l)) (J : Ideal R) (g : GQ l)
    (hact : IsActC act) (hgen : IsGen χ K m g)
    (hM1 : ∀ i j, ContinuousOn (fun σ => M σ i j) (Gj K m))
    (hM2 : ∀ σ ∈ Gj K m, ∀ τ ∈ Gj K m, M (σ * τ) = M σ * M τ)
    (hM3 : ∀ σ ∈ Gj K m, ∀ τ ∈ Gj K m, (M τ).map (act σ) = M τ)
    (hΨ : ∀ a y, Ψ (a • y) = (lam o A (φ a)).mulVec (Ψ y))
    (hα : ∀ a, lam o A (φ (α a)) = A a)
    (hc : ∀ a k, kap o (φ a) k ∈ intC (Ks K m))
    (hs : ∀ a ∈ J, ∀ k, ‖kap o (φ a) k‖ < rho1 l)
    (hn : ∀ y i, ‖Ψ y i‖ ≤ 1)
    (hσ : ∀ σ ∈ Gj K m, ∀ y, ∃ y', Ψ y' = (M σ).mulVec (fun i => act σ (Ψ y i)))
    (hH : ∀ σ ∈ Hinf K, ∀ y, Ψ y = (M σ).mulVec (fun i => act σ (Ψ y i)))
    (hg : ∀ y, ∃ y', y' - y ∈ J • (⊤ : Submodule R N) ∧
      Ψ y' = (M g).mulVec (fun i => act g (Ψ y i)))
    (c u : PadicComplex l) (hu : ‖u‖ ≤ 1) (hcu : (l : PadicComplex l) = u * c)
    (hl : ∀ j, c • (Pi.single j 1 : Fin d → PadicComplex l) ∈
      AddSubgroup.closure {v | ∃ (x : OCO LL) (y : N), v = (lam o A x).mulVec (Ψ y)}) :
    ∃ (Dm : Matrix (Fin d) (Fin d) (PadicComplex l))
      (U : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l)) (g : GQ l), IsDec act χ K m M Dm U g ∧
      ∀ a i j, (Dm⁻¹ * A a * Dm) i j ∈ intC (Ks K m) := by
  classical
  let y₀ : Fin d → N := fun j => α (o (e j).1) • b (e j).2
  let D : Matrix (Fin d) (Fin d) (PadicComplex l) := Matrix.of fun i j => Ψ (y₀ j) i
  let co : N → Fin d → PadicComplex l := fun y j => kap o (φ (b.repr y (e j).2)) (e j).1
  have hA : ∀ a y, Ψ (α a • y) = (A a).mulVec (Ψ y) := fun a y => by rw [hΨ, hα]
  have core : ∀ y, Ψ y = D.mulVec (co y) := by
    intro y
    conv_lhs => rw [← b.sum_repr y, map_sum]
    have h1 : D.mulVec (co y) = ∑ j, co y j • Ψ (y₀ j) := by
      funext i
      simp [D, Matrix.mulVec, dotProduct, mul_comm]
    have h2 : ∑ j, co y j • Ψ (y₀ j) = ∑ p : Fin f × ι,
        kap o (φ (b.repr y p.2)) p.1 • Ψ (α (o p.1) • b p.2) :=
      Equiv.sum_comp e (fun p : Fin f × ι => kap o (φ (b.repr y p.2)) p.1 • Ψ (α (o p.1) • b p.2))
    rw [h1, h2, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΨ, lam, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hA, Matrix.smul_mulVec]
  have cols : ∀ (B : Matrix (Fin d) (Fin d) (PadicComplex l)) (v : Fin d → Fin d → PadicComplex l),
      (∀ j, (fun i => B i j) = D.mulVec (v j)) → B = D * Matrix.of fun i j => v j i := by
    intro B v h
    ext i j
    exact congrFun (h j) i
  have hball : ∀ v ∈ AddSubgroup.closure
      {v | ∃ (x : OCO LL) (y : N), v = (lam o A x).mulVec (Ψ y)},
      ∃ w : Fin d → PadicComplex l, (∀ i, ‖w i‖ ≤ 1) ∧ v = D.mulVec w := by
    intro v hv
    induction hv using AddSubgroup.closure_induction with
    | mem v hv =>
      obtain ⟨x, y, rfl⟩ := hv
      refine ⟨∑ k, kap o x k • co (α (o k) • y), fun i => ?_, ?_⟩
      · rw [Finset.sum_apply]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, norm_mul]
        exact mul_le_one₀ (norm_kap_le _ _ _) (norm_nonneg _) (norm_kap_le _ _ _)
      · rw [lam, Matrix.sum_mulVec, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.smul_mulVec, Matrix.mulVec_smul, ← core, hA]
    | zero => exact ⟨0, by simp, by simp⟩
    | add v v' _ _ ih ih' =>
      obtain ⟨w, hw, rfl⟩ := ih
      obtain ⟨w', hw', rfl⟩ := ih'
      exact ⟨w + w', fun i => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hw i) (hw' i)),
        (Matrix.mulVec_add _ _ _).symm⟩
    | neg v _ ih =>
      obtain ⟨w, hw, rfl⟩ := ih
      exact ⟨-w, fun i => by simpa using hw i, (Matrix.mulVec_neg _ _).symm⟩
  have hcol : ∀ σ j, (fun i => (M σ * D.map (act σ)) i j) =
      (M σ).mulVec (fun i => act σ (Ψ (y₀ j) i)) := fun σ j => rfl
  obtain ⟨U, hU⟩ := GlobalTheory.T.decompletion_frame_of_matrix_form l act χ K m d M D g hact hgen hM1 hM2 hM3 (fun i j => hn _ _)
    (by
      choose w hw hw' using fun j => hball _ (hl j)
      refine ⟨Matrix.of fun i j => (u • w j) i, fun i j => ?_, (cols _ _ fun j => ?_).symm⟩
      · rw [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, norm_mul]
        exact mul_le_one₀ hu (norm_nonneg _) (hw j i)
      · rw [Matrix.mulVec_smul, ← hw', smul_smul, ← hcu]
        funext i
        simp [Matrix.one_apply, Pi.single_apply])
    (fun σ hσ' => by
      choose y' hy' using fun j => hσ σ hσ' (y₀ j)
      exact ⟨Matrix.of fun i j => co (y' j) i, fun i j => hc _ _,
        cols _ _ fun j => by rw [hcol, ← hy', core]⟩)
    (fun σ hσ' => by
      ext i j
      exact (congrFun (hcol σ j) i).trans (congrFun (hH σ hσ' (y₀ j)).symm i))
    (by
      choose y' hy hy' using fun j => hg (y₀ j)
      refine ⟨Matrix.of fun i j => co (y' j - y₀ j) i, fun i j => hs _ ?_ _, cols _ _ fun j => ?_⟩
      · have := hy j
        generalize y' j - y₀ j = x at this
        refine Submodule.smul_induction_on this (fun r hr n _ => ?_) (fun x y hx hy => ?_)
        · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
          exact J.mul_mem_right _ hr
        · rw [map_add, Finsupp.add_apply]
          exact J.add_mem hx hy
      · rw [← core, map_sub, hy', ← hcol]
        rfl)
  refine ⟨D, U, g, hU, fun a i j => ?_⟩
  have h1 : A a * D = D * Matrix.of fun i j => co (α a • y₀ j) i :=
    cols _ _ fun j => by rw [← core, hA]; rfl
  rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU.1, Matrix.one_mul]
  exact hc _ _
end GlobalTheory.Cyc.Decomp
