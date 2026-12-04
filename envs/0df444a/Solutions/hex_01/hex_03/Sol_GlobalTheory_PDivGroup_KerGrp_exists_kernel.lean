-- Prove2me | solution 1 for GlobalTheory.PDivGroup.KerGrp.exists_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:44:31.988358+00:00
-- url     : https://prove2.me/submissions/0fdd3161-7f48-45b1-b093-e50d41e1aa65

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_26.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHopfIdealKerIdealOfBialgHomStatement
import Definitions.hex_08.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCocommOfSurjective
import Theorems.hex_ce.hex_8f.Thm_GlobalTheory_PDivGroup_KerGrp_isCocomm_of_surjective
import Theorems.hex_b1.hex_df.Thm_GlobalTheory_PDivGroup_KerGrp_map_res_kerIdeal
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_74.hex_6b.Thm_GlobalTheory_PDivGroup_resOne_succ
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_PDivGroup_resOne_zero
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_d9.hex_cb.Thm_GlobalTheory_PDivGroup_rigLevel_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_PDiv_CocycleSum_val_tmul
import Theorems.hex_bf.hex_a9.Thm_GlobalTheory_PDiv_SemiBialgHom_levelRig_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_2d.hex_26.Thm_GlobalTheory_PDiv_isHopfIdeal_kerIdeal_of_bialgHom
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_PDiv_map_torsionIdeal
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_2e.hex_b5.Thm_GlobalTheory_PerfdLat_ConstTate_Stable_add
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.PDiv.CocycleSum.val_tmul
attribute [local simp] GlobalTheory.PDiv.SemiBialgHom.levelRig_mk
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.resOne_succ
attribute [local simp] GlobalTheory.PDivGroup.resOne_zero
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.rigLevel_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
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
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.PDivGroup GlobalTheory.PDivGroup.KerGrp
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra
namespace GlobalTheory.PDivGroup.KerGrp
namespace _root_.GlobalTheory.PDivGroup.KerGrp
theorem _root_.solution (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (G : _root_.GlobalTheory.PDivGroup p k)
    (u : G ⟶ G) (h₀ : ℕ)
    (h : ∀ n : ℕ, Module.finrank k (G.A n ⧸ _root_.GlobalTheory.PDiv.kerIdeal (u.app n)) = p ^ (n * h₀)) :
    ∃ (K : _root_.GlobalTheory.PDivGroup p k) (i : K ⟶ G), ∀ n : ℕ, Function.Surjective (i.app n) ∧
      RingHom.ker (i.app n) = _root_.GlobalTheory.PDiv.kerIdeal (u.app n) := by
  classical
  obtain ⟨I, hIdef⟩ : ∃ I : ∀ n, Ideal (G.A n),
      ∀ n, I n = _root_.GlobalTheory.PDiv.kerIdeal (u.app n) := ⟨_, fun n => rfl⟩
  haveI hH : ∀ n, (I n).IsHopfIdeal k := fun n => by
    rw [hIdef]
    exact _root_.GlobalTheory.PDiv.isHopfIdeal_kerIdeal_of_bialgHom k _ _ (u.app n)
  have hq : ∀ n, Function.Surjective (Bialgebra.Quotient.mkBialgHom (R := k) (I n)) := by
    intro n x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨a, by simp⟩
  haveI hcoc : ∀ n, IsCocomm k (G.A n ⧸ I n) := fun n =>
    _root_.GlobalTheory.PDivGroup.KerGrp.isCocomm_of_surjective _ (hq n)
  have hmapI : ∀ n, Ideal.map (G.res n : G.A (n + 1) →ₐ[k]
      G.A n) (I (n + 1)) = I n := by
    intro n
    rw [hIdef, hIdef]
    exact _root_.GlobalTheory.PDivGroup.KerGrp.map_res_kerIdeal u n
  have hle : ∀ n, I (n + 1) ≤ (I n).comap (G.res n :
      G.A (n + 1) →ₐ[k] G.A n) := fun n =>
    Ideal.map_le_iff_le_comap.1 (hmapI n).le
  let φ : ∀ n, (G.A (n + 1) ⧸ I (n + 1)) →ₐ[k] (G.A n ⧸ I n) :=
    fun n => Ideal.quotientMapₐ (I n) (G.res n :
      G.A (n + 1) →ₐ[k] G.A n) (hle n)
  have hφ : ∀ n a, φ n (Ideal.Quotient.mk (I (n + 1)) a) =
      Ideal.Quotient.mk (I n) (G.res n a) := fun n a => rfl
  have hcounit : ∀ n, (Bialgebra.counitAlgHom k _).comp (φ n) =
      Bialgebra.counitAlgHom k (G.A (n + 1) ⧸ I (n + 1)) := by
    intro n
    refine AlgHom.ext fun x => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change CoalgebraStruct.counit (R := k) (Ideal.Quotient.mk (I n) (G.res n a)) =
      CoalgebraStruct.counit (R := k) (Ideal.Quotient.mk (I (n + 1)) a)
    rw [← Bialgebra.Quotient.mkBialgHom_apply (R := k), ← Bialgebra.Quotient.mkBialgHom_apply (R := k),
      CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply,
      CoalgHomClass.counit_comp_apply]
  have hcomul : ∀ n, (Algebra.TensorProduct.map (φ n) (φ n)).comp (Bialgebra.comulAlgHom k _) =
      (Bialgebra.comulAlgHom k _).comp (φ n) := by
    intro n
    refine AlgHom.ext fun x => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Algebra.TensorProduct.map (φ n) (φ n)
        (CoalgebraStruct.comul (R := k) (Ideal.Quotient.mk (I (n + 1)) a)) =
      CoalgebraStruct.comul (R := k) (Ideal.Quotient.mk (I n) (G.res n a))
    rw [← Bialgebra.Quotient.mkBialgHom_apply (R := k) (I (n + 1)),
      ← Bialgebra.Quotient.mkBialgHom_apply (R := k) (I n),
      ← CoalgHomClass.map_comp_comul_apply (Bialgebra.Quotient.mkBialgHom (R := k) (I (n + 1))),
      ← CoalgHomClass.map_comp_comul_apply (Bialgebra.Quotient.mkBialgHom (R := k) (I n)),
      ← CoalgHomClass.map_comp_comul_apply (G.res n)]
    generalize CoalgebraStruct.comul (R := k) a = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [hφ]
    | add x y hx hy => simp only [map_add, hx, hy]
  let r : ∀ n, (G.A (n + 1) ⧸ I (n + 1)) →ₐc[k] (G.A n ⧸ I n) :=
    fun n => BialgHom.ofAlgHom (φ n) (hcounit n) (hcomul n)
  have hr : ∀ n a, r n (Ideal.Quotient.mk (I (n + 1)) a) =
      Ideal.Quotient.mk (I n) (G.res n a) := fun n a => rfl
  have hrs : ∀ n, Function.Surjective (r n) := by
    intro n x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := G.10 n a
    exact ⟨Ideal.Quotient.mk _ b, hr n b⟩
  have hker : ∀ n, RingHom.ker (r n) =
      _root_.GlobalTheory.PDiv.torsionIdeal k (G.A (n + 1) ⧸ I (n + 1)) (p ^ n) := by
    intro n
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, hr, Ideal.Quotient.eq_zero_iff_mem,
      ← _root_.GlobalTheory.PDiv.map_torsionIdeal (hq (n + 1))]
    change _ ↔ Ideal.Quotient.mk (I (n + 1)) a ∈ Ideal.map (Ideal.Quotient.mk (I (n + 1))) _
    rw [Ideal.mem_quotient_iff_mem_sup, ← G.ker_res n]
    change a ∈ Ideal.comap (G.res n : G.A (n + 1) →ₐ[k]
      G.A n) (I n) ↔ _
    rw [← hmapI n, Ideal.comap_map_of_surjective (G.res n :
      G.A (n + 1) →ₐ[k] G.A n) (G.10 n),
      ← RingHom.ker_eq_comap_bot, sup_comm]
    all_goals rfl
  have hkq : ∀ n, RingHom.ker (Bialgebra.Quotient.mkBialgHom (R := k) (I n)) =
      _root_.GlobalTheory.PDiv.kerIdeal (u.app n) := by
    intro n
    rw [← hIdef]
    ext x
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨_root_.GlobalTheory.PDivGroup.mk h₀ (fun n => G.A n ⧸ I n)
    (commRing := fun n => inferInstance) (hopf := fun n => inferInstance) (cocomm := hcoc)
    (finite := fun n => Module.Finite.of_surjective (Ideal.Quotient.mkₐ k (I n)).toLinearMap
      Ideal.Quotient.mk_surjective)
    (projective := fun n => inferInstance) (fun n q => ?_) r hrs hker,
    _root_.GlobalTheory.PDivGroup.Hom.mk (fun n => Bialgebra.Quotient.mkBialgHom (R := k) (I n))
      (fun n => ?_), fun n => ⟨hq n, ?_⟩⟩
  · rw [Module.rankAtStalk_eq_finrank_of_free]
    have hn := h n
    rw [← hIdef] at hn
    simpa using hn
  · exact DFunLike.ext _ _ fun a => rfl
  · exact hkq n
end _root_.GlobalTheory.PDivGroup.KerGrp
end GlobalTheory.PDivGroup.KerGrp
