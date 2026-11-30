-- Prove2me | solution 1 for GlobalTheory.TwistDet.sIdx_span_of_smul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:50:27.954457+00:00
-- url     : https://prove2.me/submissions/262d9611-ace6-40ac-b2f8-4eb61a2461b3

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_2b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DvdTraceOfBalancedTensor
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_18.hex_d3.Thm_GlobalTheory_length_quotient_span_eq_addVal_det
import Theorems.hex_54.hex_10.Thm_GlobalTheory_sIdx_add_and_mono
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


section
noncomputable section
open Formalism.MainNotions.IntegralHeckeForms Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
namespace GlobalTheory.TwistDet
open Module in

private theorem index_span_matrix_eq_val_det (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (W : Type) [AddCommGroup W] [Module O W] (l n : ℕ)
    (bs : Fin n → W) (m : Matrix (Fin n) (Fin n) O) (hbs : LinearIndependent O bs)
    (_hm : m.det ≠ 0) :
    Formalism.MainNotions.IntegralHeckeForms.sIdx l (Submodule.span O (Set.range bs))
      (Submodule.span O (Set.range fun a => ∑ c, m c a • bs c)) =
        Formalism.MainNotions.BlochKatoReduction.Gen.nval O l m.det := by
  classical
  set M := Submodule.span O (Set.range bs) with hM
  set N := Submodule.span O (Set.range fun a => ∑ c, m c a • bs c) with hN
  let b : Basis (Fin n) O M := Basis.span hbs
  have hb : ∀ i, (b i : W) = bs i := fun i => Basis.coe_span_apply hbs i
  let th : Fin n → M := fun a => ∑ c, m c a • b c
  have hth : ∀ a, (th a : W) = ∑ c, m c a • bs c := by
    intro a
    simp [th, hb]
  have hmap : (Submodule.span O (Set.range th)).map M.subtype = N := by
    rw [Submodule.map_span, ← Set.range_comp, hN]
    congr 2
    funext a
    exact hth a
  have hcomap : N.comap M.subtype = Submodule.span O (Set.range th) := by
    rw [← hmap, Submodule.comap_map_eq_of_injective M.injective_subtype]
  have hle : N ≤ M := by
    rw [← hmap]
    exact Submodule.map_subtype_le _ _
  have htop : M.comap N.subtype = ⊤ := Submodule.comap_subtype_eq_top.2 hle
  have hdet : b.det th = m.det := by
    rw [Basis.det_apply]
    congr 1
    ext i j
    simp [Basis.toMatrix_apply, th, Finsupp.single_apply]
  have h1 : Module.length O (M ⧸ N.comap M.subtype) = IsDiscreteValuationRing.addVal O m.det := by
    rw [hcomap, length_quotient_span_eq_addVal_det b, hdet]
  have h2 : Module.length O (N ⧸ M.comap N.subtype) = 0 := by
    rw [Module.length_eq_zero_iff, htop]
    infer_instance
  unfold Formalism.MainNotions.IntegralHeckeForms.sIdx Formalism.MainNotions.IntegralHeckeForms.lenR Formalism.MainNotions.BlochKatoReduction.Gen.nval
  rw [h1, h2]
  simp
end GlobalTheory.TwistDet
end
end

set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.IntegralHeckeForms Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
namespace GlobalTheory.TwistDet
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {W : Type}
    [AddCommGroup W] [Module O W] (l : ℕ) {n : ℕ} {bs w : Fin n → W} {x : O} {m : Matrix (Fin n) (Fin n) O}
    {V : Submodule O W} (hx : x ≠ 0) (hbs : LinearIndependent O bs)
    (hV : IsLatIn (Submodule.span O (Set.range bs)) V) (hw : ∀ a, w a ∈ V)
    (hm : ∀ a, x • w a = ∑ c, m c a • bs c) (hd : m.det ≠ 0) :
    IsLatIn (Submodule.span O (Set.range w)) V ∧
      sIdx l (Submodule.span O (Set.range bs)) (Submodule.span O (Set.range w)) = nval O l m.det - nval O l (x ^ n) := by
  have hwi : LinearIndependent O w := by
    rw [Fintype.linearIndependent_iff] at hbs ⊢
    intro v hv
    have h1 : ∑ c, (m.mulVec v) c • bs c = 0 := by
      calc ∑ c, (m.mulVec v) c • bs c = ∑ a, v a • ∑ c, m c a • bs c := by
            simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            simp only [mul_comm]
        _ = x • ∑ a, v a • w a := by
            simp only [← hm, Finset.smul_sum, smul_comm x]
        _ = 0 := by rw [hv, smul_zero]
    have h2 : m.mulVec v = 0 := funext (hbs _ h1)
    by_contra hne
    exact hd (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, fun h => hne (fun a => congrFun h a), h2⟩)
  have hle : Submodule.span O (Set.range fun a => x • w a) ≤ Submodule.span O (Set.range w) :=
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
  have hwV : Submodule.span O (Set.range w) ≤ V := Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hw a)
  have hdet : ∀ y ∈ Submodule.span O (Set.range bs), m.det • y ∈ Submodule.span O (Set.range fun a => x • w a) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, rfl⟩ := hy
      have : m.det • bs c = ∑ a, m.adjugate a c • x • w a := by
        simp only [hm, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have h3 : ∀ c', ∑ a, (m.adjugate a c * m c' a) • bs c' = (m * m.adjugate) c' c • bs c' := by
          intro c'
          rw [← Finset.sum_smul, Matrix.mul_apply]
          simp only [mul_comm]
        simp only [h3, Matrix.mul_adjugate]
        simp [Matrix.one_apply]
      rw [this]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    | zero => simp
    | add y z _ _ hy hz => rw [smul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ _ hy
  have hL2 : IsLatIn (Submodule.span O (Set.range fun a => x • w a)) V := by
    refine ⟨Submodule.fg_span (Set.finite_range _), hle.trans hwV, fun y hy => ?_⟩
    obtain ⟨c, hc, hcy⟩ := hV.2.2 y hy
    exact ⟨m.det * c, mul_ne_zero hd hc, by rw [mul_smul]; exact hdet _ hcy⟩
  have hL1 : IsLatIn (Submodule.span O (Set.range w)) V := by
    refine ⟨Submodule.fg_span (Set.finite_range _), hwV, fun y hy => ?_⟩
    obtain ⟨c, hc, hcy⟩ := hL2.2.2 y hy
    exact ⟨c, hc, hle hcy⟩
  refine ⟨hL1, ?_⟩
  have e1 := index_span_matrix_eq_val_det O W l n bs m hbs hd
  have hxd : (x • (1 : Matrix (Fin n) (Fin n) O)).det = x ^ n := by simp
  have e2 := index_span_matrix_eq_val_det O W l n w (x • 1) hwi (by rw [hxd]; exact pow_ne_zero _ hx)
  have e3 : (fun a => ∑ c, (x • (1 : Matrix (Fin n) (Fin n) O)) c a • w c) = fun a => x • w a := by
    ext a; simp [Matrix.one_apply]
  rw [e3, hxd] at e2
  simp only [← hm] at e1
  have e4 := (GlobalTheory.sIdx_add_and_mono O W l V _ _ _ hV hL1 hL2).1
  linarith
end GlobalTheory.TwistDet
