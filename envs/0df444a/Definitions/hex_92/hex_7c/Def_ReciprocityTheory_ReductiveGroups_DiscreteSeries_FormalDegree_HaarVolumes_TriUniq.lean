-- Prove2me | Definitions.hex_92.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriUniq
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriUniq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:51:15.628322+00:00
-- url     : https://prove2.me/theorems/927c4f57-fae9-564d-ac2a-b3c2cb41ffb5
-- title:
--   Tri Uniq
-- statement:
--   Definitions and structural lemmas for Tri Uniq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriUniq.lean

import Definitions.hex_a8.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriHaar
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_UpperTriangularMatrices_triCoOf_upMat
import Theorems.hex_06.hex_f8.Thm_ReciprocityTheory_ChartRestriction_DS_UpperTriangularMatrices_upMat_diag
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
noncomputable section
open Finset Matrix MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
namespace PositiveTriangularSet
theorem triCoOf_upMat (t : TriCo N) : triCoOf (upMat t) = t := by
  rcases t with ⟨d, u⟩
  refine Prod.ext ?_ ?_
  · funext j; simp [triCoOf, upMat]
  · funext ab; simp [triCoOf, upMat, ab.2.ne, ab.2]
theorem upMat_up (t : TriCo N) : (upMat t).BlockTriangular id := by
  intro i j h
  have h' : j < i := h
  simp [upMat, h'.ne', not_lt.mpr h'.le]
theorem upMat_diag (t : TriCo N) (j : Fin N) : upMat t j j = ((t.1 j : ℝ) : ℂ) := by
  simp [upMat]
theorem upMat_triCoOf_of_up (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.BlockTriangular id)
    (hd : ∀ j, (A j j).im = 0) : upMat (triCoOf A) = A := by
  ext i j
  simp only [upMat, triCoOf]
  split_ifs with h1 h2
  · subst h1; exact Complex.ext (by simp) (by simp [hd])
  · rfl
  · have : j < i := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)
    exact (@hA i j this).symm
theorem diag_mul_of_up {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.BlockTriangular id)
    (hB : B.BlockTriangular id) (j : Fin N) : (A * B) j j = A j j * B j j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)
  rcases lt_or_gt_of_ne hk with h | h
  · rw [@hA j k h, zero_mul]
  · rw [@hB k j h, mul_zero]
theorem isOpen_triPos : IsOpen (triPos N) := by
  have : triPos N = ⋂ j : Fin N, {t : TriCo N | 0 < t.1 j} := by ext; simp [triPos]
  rw [this]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const ((continuous_apply j).comp continuous_fst)
theorem continuous_upMat : Continuous (upMat : TriCo N → Matrix (Fin N) (Fin N) ℂ) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [upMat]
  split_ifs
  · exact Complex.continuous_ofReal.comp ((continuous_apply a).comp continuous_fst)
  · exact (continuous_apply _).comp continuous_snd
  · exact continuous_const
theorem continuous_triCoOf : Continuous (triCoOf : Matrix (Fin N) (Fin N) ℂ → TriCo N) := by
  refine Continuous.prodMk (continuous_pi fun j => ?_) (continuous_pi fun ab => ?_)
  · exact Complex.continuous_re.comp ((continuous_apply j).comp (continuous_apply j))
  · exact (continuous_apply _).comp (continuous_apply _)
theorem det_upMat (t : TriCo N) : (upMat t).det = ∏ j, ((t.1 j : ℝ) : ℂ) := by
  rw [det_of_isUpperTriangular (upMat_up t)]
  simp [upMat_diag]
theorem det_upMat_ne (t : TriCo N) (ht : t ∈ triPos N) : IsUnit (upMat t).det := by
  rw [det_upMat, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro j _
  exact Complex.ofReal_ne_zero.mpr (ht j).ne'
theorem inv_up (t : TriCo N) (ht : t ∈ triPos N) : (upMat t)⁻¹.BlockTriangular id := by
  let _ := (upMat t).invertibleOfIsUnitDet (det_upMat_ne t ht)
  exact blockTriangular_inv_of_blockTriangular (upMat_up t)
theorem inv_diag (t : TriCo N) (ht : t ∈ triPos N) (j : Fin N) :
    (upMat t)⁻¹ j j = (((t.1 j)⁻¹ : ℝ) : ℂ) := by
  have h1 := congrFun (congrFun (nonsing_inv_mul _ (det_upMat_ne t ht)) j) j
  rw [diag_mul_of_up (inv_up t ht) (upMat_up t), upMat_diag, Matrix.one_apply_eq] at h1
  have h2 : ((t.1 j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ht j).ne'
  rw [Complex.ofReal_inv]
  exact eq_inv_of_mul_eq_one_left h1
theorem upMat_mul_mem (a b : TriCo N) (ha : a ∈ triPos N) (hb : b ∈ triPos N) :
    upMat (triCoOf (upMat a * upMat b)) = upMat a * upMat b ∧
      triCoOf (upMat a * upMat b) ∈ triPos N := by
  have hu := (upMat_up a).mul (upMat_up b)
  have hd : ∀ j, (upMat a * upMat b) j j = (((a.1 j * b.1 j : ℝ)) : ℂ) := fun j => by
    rw [diag_mul_of_up (upMat_up a) (upMat_up b), upMat_diag, upMat_diag, Complex.ofReal_mul]
  refine ⟨upMat_triCoOf_of_up _ hu (fun j => by rw [hd]; simp), fun j => ?_⟩
  show 0 < ((upMat a * upMat b) j j).re
  rw [hd, Complex.ofReal_re]
  exact mul_pos (ha j) (hb j)
theorem upMat_inv_mem (a : TriCo N) (ha : a ∈ triPos N) :
    upMat (triCoOf (upMat a)⁻¹) = (upMat a)⁻¹ ∧ triCoOf (upMat a)⁻¹ ∈ triPos N := by
  refine ⟨upMat_triCoOf_of_up _ (inv_up a ha) (fun j => by rw [inv_diag a ha]; simp), fun j => ?_⟩
  show 0 < ((upMat a)⁻¹ j j).re
  rw [inv_diag a ha, Complex.ofReal_re]
  exact inv_pos.mpr (ha j)
theorem one_mem : upMat (triCoOf (1 : Matrix (Fin N) (Fin N) ℂ)) = 1 ∧
    triCoOf (1 : Matrix (Fin N) (Fin N) ℂ) ∈ triPos N := by
  refine ⟨upMat_triCoOf_of_up _ Matrix.blockTriangular_one (fun j => by simp), fun j => ?_⟩
  show 0 < ((1 : Matrix (Fin N) (Fin N) ℂ) j j).re
  simp
abbrev TG (N : ℕ) : Type := ↥(triPos N)
scoped instance : Mul (TG N) := ⟨fun a b => ⟨triCoOf (upMat b.1 * upMat a.1), (upMat_mul_mem b.1 a.1 b.2 a.2).2⟩⟩
scoped instance : One (TG N) := ⟨⟨triCoOf 1, one_mem.2⟩⟩
scoped instance : Inv (TG N) := ⟨fun a => ⟨triCoOf (upMat a.1)⁻¹, (upMat_inv_mem a.1 a.2).2⟩⟩
theorem upMat_tg_mul (a b : TG N) : upMat (a * b).1 = upMat b.1 * upMat a.1 :=
  (upMat_mul_mem b.1 a.1 b.2 a.2).1
theorem upMat_tg_one : upMat (1 : TG N).1 = 1 := one_mem.1
theorem upMat_tg_inv (a : TG N) : upMat a⁻¹.1 = (upMat a.1)⁻¹ := (upMat_inv_mem a.1 a.2).1
theorem tg_ext {a b : TG N} (h : upMat a.1 = upMat b.1) : a = b := by
  apply Subtype.ext
  rw [← triCoOf_upMat a.1, ← triCoOf_upMat b.1, h]
scoped instance : Group (TG N) where
  mul_assoc a b c := tg_ext (by simp only [upMat_tg_mul, Matrix.mul_assoc])
  one_mul a := tg_ext (by rw [upMat_tg_mul, upMat_tg_one, Matrix.mul_one])
  mul_one a := tg_ext (by rw [upMat_tg_mul, upMat_tg_one, Matrix.one_mul])
  inv_mul_cancel a := tg_ext (by
    rw [upMat_tg_mul, upMat_tg_inv, upMat_tg_one, mul_nonsing_inv _ (det_upMat_ne a.1 a.2)])
theorem continuous_tg_mul : Continuous fun p : TG N × TG N => p.1 * p.2 :=
  Continuous.subtype_mk (continuous_triCoOf.comp
    ((continuous_upMat.comp (continuous_subtype_val.comp continuous_snd)).matrix_mul
      (continuous_upMat.comp (continuous_subtype_val.comp continuous_fst)))) _
theorem continuous_tg_inv : Continuous fun a : TG N => a⁻¹ := by
  refine Continuous.subtype_mk (continuous_triCoOf.comp ?_) _
  rw [continuous_iff_continuousAt]
  intro a
  have hd : (upMat a.1).det ≠ 0 := (det_upMat_ne a.1 a.2).ne_zero
  have hinv : ContinuousAt Ring.inverse (upMat a.1).det := by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hd
  exact (continuousAt_matrix_inv (upMat a.1) hinv).comp (f := fun x : TG N => upMat x.1)
    (continuous_upMat.comp continuous_subtype_val).continuousAt
scoped instance : IsTopologicalGroup (TG N) where
  continuous_mul := continuous_tg_mul
  continuous_inv := continuous_tg_inv
scoped instance : LocallyCompactSpace (TG N) := isOpen_triPos.locallyCompactSpace
end PositiveTriangularSet
end ReciprocityTheory.ChartRestriction.DS


