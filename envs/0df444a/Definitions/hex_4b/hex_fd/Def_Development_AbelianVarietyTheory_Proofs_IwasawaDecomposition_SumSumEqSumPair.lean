-- Prove2me | Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T18:49:30.980585+00:00
-- url     : https://prove2.me/theorems/4bfdb132-d9e6-5644-9819-3555a0693e31
-- title:
--   Sum Sum Eq Sum Pair
-- statement:
--   Definitions and structural lemmas for Sum Sum Eq Sum Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SumSumEqSumPair.lean

import Mathlib
import Definitions.hex_7d.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PolyRep
import Definitions.hex_b3.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AevalDualModel
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_49.hex_81.Thm_GlobalTheory_FlagBundle_Par_mul
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_FlagBundle_Par_one
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_44.hex_65.Thm_GlobalTheory_IsAmpleLB_tensor
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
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
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_SheafLES_map_apply
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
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
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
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
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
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
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagBundle
open scoped Matrix
namespace GlobalTheory.GoodMetric
namespace ChernSpan
variable {R : Type} [CommRing R]
def blockSum {M N : ℕ} (a : Matrix (Fin M) (Fin M) R) (b : Matrix (Fin N) (Fin N) R) :
    Matrix (Fin (M + N)) (Fin (M + N)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks a 0 0 b)
def kron {M N : ℕ} (a : Matrix (Fin M) (Fin M) R) (b : Matrix (Fin N) (Fin N) R) :
    Matrix (Fin (M * N)) (Fin (M * N)) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) a b)
abbrev Pair (M : ℕ) : Type := {p : Fin M × Fin M // p.1 < p.2}
abbrev pairCard (M : ℕ) : ℕ := Fintype.card (Pair M)
def pairEquiv (M : ℕ) : Fin (pairCard M) ≃ Pair M := (Fintype.equivFin (Pair M)).symm
def wedgeRaw {M : ℕ} (a : Matrix (Fin M) (Fin M) R) : Matrix (Pair M) (Pair M) R :=
  Matrix.of fun p q => a p.1.1 q.1.1 * a p.1.2 q.1.2 - a p.1.2 q.1.1 * a p.1.1 q.1.2
def wedge2 {M : ℕ} (a : Matrix (Fin M) (Fin M) R) : Matrix (Fin (pairCard M)) (Fin (pairCard M)) R :=
  Matrix.reindex (pairEquiv M).symm (pairEquiv M).symm (wedgeRaw a)
def wedgeLieRaw {M : ℕ} (L : Matrix (Fin M) (Fin M) R) : Matrix (Pair M) (Pair M) R :=
  Matrix.of fun p q =>
    L p.1.1 q.1.1 * (1 : Matrix (Fin M) (Fin M) R) p.1.2 q.1.2 +
      (1 : Matrix (Fin M) (Fin M) R) p.1.1 q.1.1 * L p.1.2 q.1.2 -
      L p.1.2 q.1.1 * (1 : Matrix (Fin M) (Fin M) R) p.1.1 q.1.2 -
      (1 : Matrix (Fin M) (Fin M) R) p.1.2 q.1.1 * L p.1.1 q.1.2
def wedge2Lie {M : ℕ} (L : Matrix (Fin M) (Fin M) R) : Matrix (Fin (pairCard M)) (Fin (pairCard M)) R :=
  Matrix.reindex (pairEquiv M).symm (pairEquiv M).symm (wedgeLieRaw L)
section Laws
variable {M N : ℕ}
theorem blockSum_map {S : Type} [CommRing S] (f : R →+* S) (a : Matrix (Fin M) (Fin M) R)
    (b : Matrix (Fin N) (Fin N) R) : (blockSum a b).map f = blockSum (a.map f) (b.map f) := by
  ext i j
  simp only [blockSum, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
  rcases finSumFinEquiv.symm i with x | x <;> rcases finSumFinEquiv.symm j with y | y <;> simp
theorem blockSum_one : blockSum (1 : Matrix (Fin M) (Fin M) R) (1 : Matrix (Fin N) (Fin N) R) = 1 := by
  simp [blockSum, Matrix.fromBlocks_one]
theorem blockSum_mul (a a' : Matrix (Fin M) (Fin M) R) (b b' : Matrix (Fin N) (Fin N) R) :
    blockSum (a * a') (b * b') = blockSum a b * blockSum a' b' := by
  simp [blockSum, Matrix.fromBlocks_multiply, Matrix.submatrix_mul_equiv]
theorem blockSum_transpose (a : Matrix (Fin M) (Fin M) R) (b : Matrix (Fin N) (Fin N) R) :
    blockSum aᵀ bᵀ = (blockSum a b)ᵀ := by
  simp [blockSum, Matrix.fromBlocks_transpose, Matrix.transpose_submatrix]
theorem kron_map {S : Type} [CommRing S] (f : R →+* S) (a : Matrix (Fin M) (Fin M) R)
    (b : Matrix (Fin N) (Fin N) R) : (kron a b).map f = kron (a.map f) (b.map f) := by
  ext i j
  simp [kron]
theorem kron_one : kron (1 : Matrix (Fin M) (Fin M) R) (1 : Matrix (Fin N) (Fin N) R) = 1 := by
  simp [kron, Matrix.one_kronecker_one]
theorem kron_mul (a a' : Matrix (Fin M) (Fin M) R) (b b' : Matrix (Fin N) (Fin N) R) :
    kron (a * a') (b * b') = kron a b * kron a' b' := by
  simp [kron, Matrix.mul_kronecker_mul, Matrix.submatrix_mul_equiv]
theorem kron_transpose (a : Matrix (Fin M) (Fin M) R) (b : Matrix (Fin N) (Fin N) R) :
    kron aᵀ bᵀ = (kron a b)ᵀ := by
  ext i j
  simp [kron]
theorem sum_sum_eq_sum_pair (F : Fin M → Fin M → R) :
    ∑ x, ∑ y, F x y = ∑ r : Pair M, (F r.1.1 r.1.2 + F r.1.2 r.1.1) + ∑ x, F x x := by
  have key : ∀ G : Fin M → Fin M → R, ∑ r : Pair M, G r.1.1 r.1.2 = ∑ x, ∑ y, if x < y then G x y else 0 := by
    intro G
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin M × Fin M => p.1 < p.2) (fun x => by simp)
      (fun p => G p.1 p.2), Finset.sum_filter, Fintype.sum_prod_type]
  have key' := key (fun x y => F y x)
  rw [Finset.sum_add_distrib, key, key']
  have h : ∀ x y, F x y = (if x < y then F x y else 0) + (if y < x then F x y else 0) + (if x = y then F x y else 0) := by
    intro x y
    rcases lt_trichotomy x y with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  calc ∑ x, ∑ y, F x y
      = ∑ x, ∑ y, ((if x < y then F x y else 0) + (if y < x then F x y else 0) + (if x = y then F x y else 0)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h x y
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · congr 1
          rw [Finset.sum_comm]
        · refine Finset.sum_congr rfl fun x _ => ?_
          simp [eq_comm]
theorem wedge2_map {S : Type} [CommRing S] (f : R →+* S) (a : Matrix (Fin M) (Fin M) R) :
    (wedge2 a).map f = wedge2 (a.map f) := by
  ext p q
  simp [wedge2, wedgeRaw]
theorem wedgeRaw_one : wedgeRaw (1 : Matrix (Fin M) (Fin M) R) = 1 := by
  ext ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩
  simp only [wedgeRaw, Matrix.of_apply, Matrix.one_apply, Subtype.mk.injEq, Prod.mk.injEq]
  have h0 : (if j = k then (1 : R) else 0) * (if i = l then 1 else 0) = 0 := by
    by_cases h3 : j = k
    · by_cases h4 : i = l
      · subst h3; subst h4; exact absurd (hij.trans hkl) (lt_irrefl _)
      · simp [h4]
    · simp [h3]
  rw [h0, sub_zero]
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2]
theorem wedgeRaw_mul (a b : Matrix (Fin M) (Fin M) R) : wedgeRaw (a * b) = wedgeRaw a * wedgeRaw b := by
  ext ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩
  rw [Matrix.mul_apply]
  show (a * b) i k * (a * b) j l - (a * b) j k * (a * b) i l = ∑ r : Pair M,
    (a i r.1.1 * a j r.1.2 - a j r.1.1 * a i r.1.2) * (b r.1.1 k * b r.1.2 l - b r.1.2 k * b r.1.1 l)
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have e : ∀ x y, a i x * b x k * (a j y * b y l) - a j x * b x k * (a i y * b y l)
      = (a i x * a j y - a j x * a i y) * (b x k * b y l) := fun x y => by ring
  simp only [e]
  rw [sum_sum_eq_sum_pair]
  have hz : ∑ x, (a i x * a j x - a j x * a i x) * (b x k * b x l) = 0 :=
    Finset.sum_eq_zero fun x _ => by ring
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring
theorem wedgeRaw_transpose (a : Matrix (Fin M) (Fin M) R) : wedgeRaw aᵀ = (wedgeRaw a)ᵀ := by
  ext p q
  simp only [wedgeRaw, Matrix.of_apply, Matrix.transpose_apply]
  ring
theorem wedge2_one : wedge2 (1 : Matrix (Fin M) (Fin M) R) = 1 := by
  simp [wedge2, wedgeRaw_one]
theorem wedge2_mul (a b : Matrix (Fin M) (Fin M) R) : wedge2 (a * b) = wedge2 a * wedge2 b := by
  simp [wedge2, wedgeRaw_mul, Matrix.submatrix_mul_equiv]
theorem wedge2_transpose (a : Matrix (Fin M) (Fin M) R) : wedge2 aᵀ = (wedge2 a)ᵀ := by
  simp [wedge2, wedgeRaw_transpose, Matrix.transpose_submatrix]
end Laws
end ChernSpan
namespace PolyRep
variable {ι : Type} {m : ι → ℕ}
open ChernSpan
theorem evEnt_blockSum {M N : ℕ} (P : Matrix (Fin M) (Fin M) (MvPolynomial (EntIx m) ℤ))
    (Q : Matrix (Fin N) (Fin N) (MvPolynomial (EntIx m) ℤ)) {R : Type} [CommRing R] (A : Mat m R) :
    evEnt (blockSum P Q) A = blockSum (evEnt P A) (evEnt Q A) := by
  have h := blockSum_map (aeval fun v : EntIx m => A v.1 v.2.1 v.2.2).toRingHom P Q
  simpa [evEnt] using h
theorem evEnt_kron {M N : ℕ} (P : Matrix (Fin M) (Fin M) (MvPolynomial (EntIx m) ℤ))
    (Q : Matrix (Fin N) (Fin N) (MvPolynomial (EntIx m) ℤ)) {R : Type} [CommRing R] (A : Mat m R) :
    evEnt (kron P Q) A = kron (evEnt P A) (evEnt Q A) := by
  have h := kron_map (aeval fun v : EntIx m => A v.1 v.2.1 v.2.2).toRingHom P Q
  simpa [evEnt] using h
theorem evEnt_wedge2 {M : ℕ} (P : Matrix (Fin M) (Fin M) (MvPolynomial (EntIx m) ℤ))
    {R : Type} [CommRing R] (A : Mat m R) :
    evEnt (ChernSpan.wedge2 P) A = ChernSpan.wedge2 (evEnt P A) := by
  have h := wedge2_map (aeval fun v : EntIx m => A v.1 v.2.1 v.2.2).toRingHom P
  simpa [evEnt] using h
def zero (m : ι → ℕ) : PolyRep m where
  M := 0
  ent := 0
  one R _ := by ext i; exact i.elim0
  mul R _ A B := by ext i; exact i.elim0
  transp R _ A := by ext i; exact i.elim0
def triv (m : ι → ℕ) : PolyRep m where
  M := 1
  ent := 1
  one R _ := by ext i j; simp [evEnt, Matrix.one_apply]
  mul R _ A B := by ext i j; simp [evEnt, Matrix.one_apply]
  transp R _ A := by ext i j; simp [evEnt, Matrix.one_apply, eq_comm]
def sum (ρ σ : PolyRep m) : PolyRep m where
  M := ρ.M + σ.M
  ent := blockSum ρ.ent σ.ent
  one R _ := by rw [evEnt_blockSum, ρ.one R, σ.one R, blockSum_one]
  mul R _ A B := by rw [evEnt_blockSum, evEnt_blockSum, evEnt_blockSum, ρ.mul R, σ.mul R, blockSum_mul]
  transp R _ A := by rw [evEnt_blockSum, evEnt_blockSum, ρ.transp R, σ.transp R, blockSum_transpose]
def nsum (ρ : PolyRep m) (k : ℕ) : PolyRep m :=
  Nat.rec (zero m) (fun _ σ => σ.sum ρ) k
def tensor (ρ σ : PolyRep m) : PolyRep m where
  M := ρ.M * σ.M
  ent := kron ρ.ent σ.ent
  one R _ := by rw [evEnt_kron, ρ.one R, σ.one R, kron_one]
  mul R _ A B := by rw [evEnt_kron, evEnt_kron, evEnt_kron, ρ.mul R, σ.mul R, kron_mul]
  transp R _ A := by rw [evEnt_kron, evEnt_kron, ρ.transp R, σ.transp R, kron_transpose]
def wedge2 (ρ : PolyRep m) : PolyRep m where
  M := pairCard ρ.M
  ent := ChernSpan.wedge2 ρ.ent
  one R _ := by rw [evEnt_wedge2, ρ.one R, wedge2_one]
  mul R _ A B := by rw [evEnt_wedge2, evEnt_wedge2, evEnt_wedge2, ρ.mul R, wedge2_mul]
  transp R _ A := by rw [evEnt_wedge2, evEnt_wedge2, ρ.transp R, wedge2_transpose]
def ptr [Fintype ι] (ρ : PolyRep m) (i : ℕ) {S : Type} [CommRing S] (A : Mat m S) : S :=
  ((ρ.lie A) ^ i).trace
end PolyRep
namespace ChernSpan
variable {ι : Type}
def Reach [Fintype ι] (m : ι → ℕ) (n : ℕ) (S : Type) [CommRing S] [Algebra ℝ S] : Submodule ℝ (Mat m S → S) :=
  Submodule.span ℝ (Set.range fun ρ : PolyRep m => fun A : Mat m S => (Matrix.charpolyRev (-(ρ.lie A))).coeff n)
def trProd {m : ι → ℕ} (l : List (ι × ℕ)) {S : Type} [CommRing S] (A : Mat m S) : S :=
  (l.map fun x => ((A x.1) ^ x.2).trace).prod
def TrSpan (m : ι → ℕ) (w : ℕ) (S : Type) [CommRing S] [Algebra ℝ S] : Submodule ℝ (Mat m S → S) :=
  Submodule.span ℝ {f | ∃ l : List (ι × ℕ), (∀ x ∈ l, 1 ≤ x.2) ∧ (l.map Prod.snd).sum = w ∧ f = fun A => trProd l A}
end ChernSpan
end GlobalTheory.GoodMetric


