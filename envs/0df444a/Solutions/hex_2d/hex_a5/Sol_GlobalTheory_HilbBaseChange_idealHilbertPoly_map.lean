-- Prove2me | solution 1 for GlobalTheory.HilbBaseChange.idealHilbertPoly_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:16:05.354889+00:00
-- url     : https://prove2.me/submissions/74416601-d1f8-4f2a-a5b2-a63fcea6a970

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsAlgebraicIndependentGenericPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_MvPolynomialIsHomogeneousComapWeighted
import Definitions.hex_93.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealQuotientHilbertPolyMapBaseChange
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_89.hex_11.Thm_GlobalTheory_GaloisDescent_contract_smul
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_GaloisDescent_mem_rationalPart
import Theorems.hex_55.hex_0e.Thm_GlobalTheory_GaloisDescent_quotientEquivOfMapEq_tmul
import Theorems.hex_42.hex_a7.Thm_GlobalTheory_GaloisDescent_rationalPart_baseChange
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_b3.hex_84.Thm_GlobalTheory_ProjCut_finrank_homogeneousSubmodule
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_b6.hex_bb.Thm_GlobalTheory_eventually_finrank_quotPiece
import Theorems.hex_e4.hex_57.Thm_GlobalTheory_finrank_quotPiece_add
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GaloisDescent.contract_smul
attribute [local simp] GlobalTheory.GaloisDescent.mem_rationalPart
attribute [local simp] GlobalTheory.GaloisDescent.quotientEquivOfMapEq_tmul
attribute [local simp] GlobalTheory.GaloisDescent.rationalPart_baseChange
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60


section
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt Filter
open scoped ENNReal
namespace GlobalTheory.HilbBaseChange
open Module TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial Filter in
open scoped ENNReal in
open Module TensorProduct in
attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem homogeneousComponent_map_algebraMap {σ K L : Type} [Field K] [Field L] [Algebra K L] (n : ℕ) (p : MvPolynomial σ K) :
    homogeneousComponent n (MvPolynomial.map (algebraMap K L) p) =
      MvPolynomial.map (algebraMap K L) (homogeneousComponent n p) := by
  ext d
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp
open MvPolynomial Filter in
open scoped ENNReal in
open Module TensorProduct in
attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem homogeneousComponent_mem_span_map_homogeneous {σ K L : Type} [Field K] [Field L] [Algebra K L]
    (P : Ideal (MvPolynomial σ K)) (hP : ∀ g ∈ P, ∀ n : ℕ, homogeneousComponent n g ∈ P)
    {g : MvPolynomial σ L}
    (hg : g ∈ Submodule.span L ((MvPolynomial.map (algebraMap K L)) '' (P : Set (MvPolynomial σ K))))
    (n : ℕ) :
    homogeneousComponent n g ∈ Submodule.span L ((MvPolynomial.map (algebraMap K L)) ''
      ((P.restrictScalars K ⊓ homogeneousSubmodule σ K n : Submodule K (MvPolynomial σ K)) :
        Set (MvPolynomial σ K))) := by
  induction hg using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨q, hq, rfl⟩ := hy
    rw [homogeneousComponent_map_algebraMap]
    exact Submodule.subset_span ⟨_, ⟨hP q hq n, homogeneousComponent_mem n q⟩, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy
open MvPolynomial Filter in
open scoped ENNReal in
open Module TensorProduct in
attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem mem_span_image_of_mem_ideal_map {σ K L : Type} [Field K] [Field L] [Algebra K L]
    (P : Ideal (MvPolynomial σ K)) {g : MvPolynomial σ L}
    (hg : g ∈ P.map (MvPolynomial.map (algebraMap K L) : MvPolynomial σ K →+* MvPolynomial σ L)) :
    g ∈ Submodule.span L ((MvPolynomial.map (algebraMap K L)) '' (P : Set (MvPolynomial σ K))) := by
  obtain ⟨M, hM⟩ : ∃ M : Submodule L (MvPolynomial σ L),
      M = Submodule.span L ((MvPolynomial.map (algebraMap K L)) '' (P : Set (MvPolynomial σ K))) :=
    ⟨_, rfl⟩
  rw [← hM]
  have hX : ∀ (i : σ) (x : MvPolynomial σ L), x ∈ M → X i * x ∈ M := by
    intro i x hx
    rw [hM] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨q, hq, rfl⟩ := hy
      refine Submodule.subset_span ⟨X i * q, P.mul_mem_left _ hq, ?_⟩
      simp
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  have hmul : ∀ (a x : MvPolynomial σ L), x ∈ M → a * x ∈ M := by
    intro a x hx
    induction a using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.C_mul']; exact M.smul_mem c hx
    | add p q hp hq => rw [add_mul]; exact M.add_mem hp hq
    | mul_X p i hp =>
      rw [show p * X i * x = X i * (p * x) by ring]
      exact hX i _ hp
  induction hg using Submodule.span_induction with
  | mem y hy => rw [hM]; exact Submodule.subset_span hy
  | zero => exact M.zero_mem
  | add y z _ _ hy hz => exact M.add_mem hy hz
  | smul a y _ hy => exact hmul a y hy
open MvPolynomial Filter in
open scoped ENNReal in
open Module TensorProduct in
attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem decompose_coe_eq_homogeneousComponent {σ L : Type} [Field L]
    (g : MvPolynomial σ L) (n : ℕ) :
    letI := MvPolynomial.gradedAlgebra (σ := σ) (R := L)
    (((DirectSum.decompose (homogeneousSubmodule σ L)) g) n : MvPolynomial σ L) =
      homogeneousComponent n g := by
  letI := MvPolynomial.gradedAlgebra (σ := σ) (R := L)
  conv_lhs => rw [← sum_homogeneousComponent g]
  rw [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
  by_cases hn : n ∈ Finset.range (g.totalDegree + 1)
  · rw [Finset.sum_eq_single n]
    · exact DirectSum.decompose_of_mem_same _ (homogeneousComponent_mem n g)
    · intro i _ hi
      exact DirectSum.decompose_of_mem_ne _ (homogeneousComponent_mem i g) hi
    · intro h; exact absurd hn h
  · rw [homogeneousComponent_eq_zero]
    · refine Finset.sum_eq_zero fun i hi => ?_
      exact DirectSum.decompose_of_mem_ne _ (homogeneousComponent_mem i g) (by rintro rfl; exact hn hi)
    · simp at hn; omega
open MvPolynomial Filter in
open scoped ENNReal in
open Module TensorProduct in
attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem linearIndependent_map_algebraMap {σ K L : Type} [Field K] [Field L] [Algebra K L] {ι : Type} {v : ι → MvPolynomial σ K}
    (hv : LinearIndependent K v) :
    LinearIndependent L (fun i => MvPolynomial.map (algebraMap K L) (v i)) := by
  have h := Module.Flat.linearIndependent_one_tmul (S := L) hv
  have h2 := h.map' (algebraTensorAlgEquiv K L).toLinearEquiv.toLinearMap
    (algebraTensorAlgEquiv K L).toLinearEquiv.ker
  have he : (fun i => MvPolynomial.map (algebraMap K L) (v i)) =
      (algebraTensorAlgEquiv K L).toLinearEquiv.toLinearMap ∘ fun i => (1 : L) ⊗ₜ[K] v i := by
    funext i
    simp [algebraTensorAlgEquiv_tmul]
  rw [he]
  exact h2
open MvPolynomial Filter in
open scoped ENNReal in
open Module TensorProduct in
attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem finrank_span_map_algebraMap_eq {σ K L : Type} [Field K] [Field L] [Algebra K L]
    (W : Submodule K (MvPolynomial σ K)) [FiniteDimensional K W] :
    Module.finrank L (Submodule.span L ((MvPolynomial.map (algebraMap K L)) '' (W : Set (MvPolynomial σ K)))) =
      Module.finrank K W := by
  let b := Module.finBasis K W
  let v : Fin (Module.finrank K W) → MvPolynomial σ L :=
    fun i => MvPolynomial.map (algebraMap K L) (b i : MvPolynomial σ K)
  have hli : LinearIndependent L v :=
    linearIndependent_map_algebraMap (b.linearIndependent.map' W.subtype (Submodule.ker_subtype W))
  have hspan : Submodule.span L (Set.range v) =
      Submodule.span L ((MvPolynomial.map (algebraMap K L)) '' (W : Set (MvPolynomial σ K))) := by
    apply le_antisymm
    · refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨_, (b i).2, rfl⟩
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨w, hw, rfl⟩
      have hw' : (⟨w, hw⟩ : W) ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
      have key : ∀ x : W, x ∈ Submodule.span K (Set.range b) →
          MvPolynomial.map (algebraMap K L) (x : MvPolynomial σ K) ∈
            (Submodule.span L (Set.range v)).restrictScalars K := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨i, rfl⟩ := hy
          exact Submodule.subset_span ⟨i, rfl⟩
        | zero => simp
        | add y z _ _ hy hz => simpa using Submodule.add_mem _ hy hz
        | smul c y _ hy =>
          have : MvPolynomial.map (algebraMap K L) ((c • y : W) : MvPolynomial σ K) =
              c • MvPolynomial.map (algebraMap K L) (y : MvPolynomial σ K) := by
            simp [MvPolynomial.smul_eq_C_mul, Algebra.smul_def]
          rw [this]
          exact Submodule.smul_mem _ c hy
      exact key _ hw'
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
end GlobalTheory.HilbBaseChange
end

set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt Filter
open scoped ENNReal
open GlobalTheory GlobalTheory.HilbBaseChange
open Module TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial Filter
open scoped ENNReal
open Module TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.HilbBaseChange
namespace _root_.GlobalTheory.HilbBaseChange
theorem _root_.solution : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (N : ℕ) (P : Ideal (MvPolynomial (Fin N) K)), (∀ g ∈ P, ∀ n : ℕ, homogeneousComponent n g ∈ P) → (∀ g ∈ P.map (MvPolynomial.map (algebraMap K L) : MvPolynomial (Fin N) K →+* MvPolynomial (Fin N) L), ∀ n : ℕ, homogeneousComponent n g ∈ P.map (MvPolynomial.map (algebraMap K L) : MvPolynomial (Fin N) K →+* MvPolynomial (Fin N) L)) ∧ _root_.GlobalTheory.idealHilbertPoly (P.map (MvPolynomial.map (algebraMap K L) : MvPolynomial (Fin N) K →+* MvPolynomial (Fin N) L)) = _root_.GlobalTheory.idealHilbertPoly P := by
  intro K L _ _ _ N P hP
  have hW : ∀ n : ℕ,
      (P.map (MvPolynomial.map (algebraMap K L) : MvPolynomial (Fin N) K →+* MvPolynomial (Fin N) L)).restrictScalars L ⊓
          homogeneousSubmodule (Fin N) L n =
        Submodule.span L ((MvPolynomial.map (algebraMap K L)) ''
          ((P.restrictScalars K ⊓ homogeneousSubmodule (Fin N) K n : Submodule K (MvPolynomial (Fin N) K)) :
            Set (MvPolynomial (Fin N) K))) := by
    intro n
    apply le_antisymm
    · rintro g ⟨hg1, hg2⟩
      have := homogeneousComponent_mem_span_map_homogeneous P hP (mem_span_image_of_mem_ideal_map P hg1) n
      rwa [homogeneousComponent_of_mem hg2, if_pos rfl] at this
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
      exact ⟨Ideal.mem_map_of_mem _ hw1,
        (mem_homogeneousSubmodule _ _).2 (((mem_homogeneousSubmodule _ _).1 hw2).map _)⟩
  have hA : ∀ g ∈ P.map (MvPolynomial.map (algebraMap K L) : MvPolynomial (Fin N) K →+* MvPolynomial (Fin N) L),
      ∀ n : ℕ, homogeneousComponent n g ∈
        P.map (MvPolynomial.map (algebraMap K L) : MvPolynomial (Fin N) K →+* MvPolynomial (Fin N) L) := by
    intro g hg n
    have h := homogeneousComponent_mem_span_map_homogeneous P hP (mem_span_image_of_mem_ideal_map P hg) n
    rw [← hW n] at h
    exact h.1
  refine ⟨hA, ?_⟩
  have hhomP : Ideal.IsHomogeneous (homogeneousSubmodule (Fin N) K) P := by
    intro i r hr
    rw [decompose_coe_eq_homogeneousComponent]
    exact hP r hr i
  have hhomQ : Ideal.IsHomogeneous (homogeneousSubmodule (Fin N) L)
      (P.map (MvPolynomial.map (algebraMap K L) : MvPolynomial (Fin N) K →+* MvPolynomial (Fin N) L)) := by
    intro i r hr
    rw [decompose_coe_eq_homogeneousComponent]
    exact hA r hr i
  have hdim : ∀ n : ℕ,
      Module.finrank L (_root_.GlobalTheory.quotPiece
        (P.map (MvPolynomial.map (algebraMap K L) : MvPolynomial (Fin N) K →+* MvPolynomial (Fin N) L)) (n : ℤ)) =
      Module.finrank K (_root_.GlobalTheory.quotPiece P (n : ℤ)) := by
    intro n
    have h1 := _root_.GlobalTheory.finrank_quotPiece_add
      (P.map (MvPolynomial.map (algebraMap K L) : MvPolynomial (Fin N) K →+* MvPolynomial (Fin N) L)) n
    have h2 := _root_.GlobalTheory.finrank_quotPiece_add P n
    rw [hW n, finrank_span_map_algebraMap_eq, _root_.GlobalTheory.ProjCut.finrank_homogeneousSubmodule] at h1
    rw [_root_.GlobalTheory.ProjCut.finrank_homogeneousSubmodule] at h2
    omega
  obtain ⟨n₀, hn₀⟩ := ((_root_.GlobalTheory.eventually_finrank_quotPiece hhomQ).and
    (_root_.GlobalTheory.eventually_finrank_quotPiece hhomP)).exists_forall_of_atTop
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((m + n₀ : ℕ) : ℚ)) ?_ ?_
  · intro a b h
    simpa using h
  · intro m
    obtain ⟨h1, h2⟩ := hn₀ (m + n₀) (by omega)
    simp only [Set.mem_setOf_eq]
    rw [← h1, ← h2, hdim]
end _root_.GlobalTheory.HilbBaseChange
end GlobalTheory.HilbBaseChange
