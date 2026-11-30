-- Prove2me | solution 1 for GlobalTheory.CMVal.ObjModel.exists_isHeckeL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:21:05.974129+00:00
-- url     : https://prove2.me/submissions/0f525203-b969-45ee-a6e8-f992272b2ce0

import Mathlib
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_f2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfVal
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasSumZeroOfTwoLe
import Theorems.hex_52.hex_a8.Thm_GlobalTheory_CMVal_ObjModel_absNorm_rat
import Theorems.hex_9e.hex_ce.Thm_GlobalTheory_CMVal_ObjModel_val_rat_one
import Theorems.hex_41.hex_67.Thm_GlobalTheory_CMVal_ObjModel_val_rat_self
import Theorems.hex_b0.hex_b6.Thm_GlobalTheory_CMVal_ObjModel_finOrder_rat
import Theorems.hex_d7.hex_21.Thm_GlobalTheory_CMVal_ObjModel_exists_dirichlet
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_68.hex_c1.Thm_GlobalTheory_CMVal_ValEx_continuous_finOf
import Theorems.hex_74.hex_9a.Thm_GlobalTheory_CMVal_ValEx_continuous_locU
import Theorems.hex_8f.hex_be.Thm_GlobalTheory_CMVal_ValEx_exists_locChar
import Theorems.hex_39.hex_1f.Thm_GlobalTheory_CMVal_ValEx_exp_one_sq
import Theorems.hex_d3.hex_01.Thm_GlobalTheory_CMVal_ValEx_finIdele_mem
import Theorems.hex_64.hex_f9.Thm_GlobalTheory_CMVal_ValEx_isOpen_unitI
import Theorems.hex_0e.hex_69.Thm_GlobalTheory_CMVal_ValEx_locU_of_supp
import Theorems.hex_33.hex_4b.Thm_GlobalTheory_CMVal_ValEx_locU_single
import Theorems.hex_3c.hex_20.Thm_GlobalTheory_CMVal_ValEx_mem_unitI
import Theorems.hex_77.hex_a1.Thm_GlobalTheory_CMVal_ValEx_val_alg
import Theorems.hex_31.hex_4b.Thm_GlobalTheory_CMVal_ValEx_val_int_le
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_88.hex_d4.Thm_GlobalTheory_CMVal_suppAt_single
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ce.hex_a0.Thm_GlobalTheory_exists_unitary_char_of_open_subgroup_and_hom
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.ObjModel
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} [Fintype I]
open GlobalTheory.CMVal.ValEx Rat.HeightOneSpectrum
namespace GlobalTheory.CMVal.ObjModel
theorem _root_.solution : ∃ (χ : HChar ℚ) (D : DirichletCharacter ℂ 9), IsUnitary χ ∧ D ≠ 1 ∧ (∃ w, ¬ χ.UnrAt w) ∧
    IsHeckeL χ (DirichletCharacter.LFunction D) := by
  let w : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm ⟨3, Nat.prime_three⟩
  have hw : (primesEquiv w : ℕ) = 3 := congrArg Subtype.val (primesEquiv.apply_symm_apply _)
  have hw3 : w.valuation ℚ ((3 : ℕ) : ℚ) = WithZero.exp (-1 : ℤ) := by rw [← hw]; exact val_rat_self w
  let u : ℚˣ := Units.mk0 ((4 : ℕ) : ℚ) (by norm_num)
  obtain ⟨ch, hc1, hc2, hc3, hc4, hc5⟩ := exists_locChar Nat.prime_three (by norm_num) w hw3 1 u (by simp [u]; norm_num)
  obtain ⟨χ, h1, h3, h4, h5⟩ := exists_unitary_char_of_open_subgroup_and_hom (Ideles ℚ) ℚˣ unitI isOpen_unitI
    (Neutral.B1.diagUnits ℚ) 1 (ch.comp ((locU w).comp finOf))
    (hc1.comp ((continuous_locU w).comp continuous_finOf)) (fun x => hc2 _) (by simp) (fun k hk => by
      have := hc4 k (finOrder_rat k fun p => by rw [← val_alg]; exact mem_unitI.1 hk p)
      exact this.symm)
  let X : HChar ℚ := ⟨χ, h1, fun k => h5 k⟩
  have hloc : ∀ P (x : (P.adicCompletion ℚ)ˣ), Valued.v (x : P.adicCompletion ℚ) = 1 → X.loc P x = ch (locU w (single P x)) :=
    fun P x hx => h4 _ (finIdele_mem (suppAt_single P x) (by rw [single_self, hx]))
  obtain ⟨D, hD⟩ := exists_dirichlet (ch.comp (toLoc w))⁻¹ fun n m hn hm h3n hnm => by
    have h3m : ¬ 3 ∣ m := fun h => h3n ((hnm.dvd_iff (by norm_num)).2 h)
    have vn := val_rat_one w (n := n) (by rwa [hw])
    have vm := val_rat_one w (n := m) (by rwa [hw])
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply, inv_inj, eq_comm, ← div_eq_one, ← map_div]
    obtain ⟨t, ht⟩ := hnm.dvd
    have ht' : (m : ℚ) - n = 3 * 3 * t := by exact_mod_cast ht
    refine hc3 _ ⟨?_, ?_⟩
    · change Valued.v (algebraMap ℚ (w.adicCompletion ℚ) _) = 1
      rw [val_alg]; simp [vn, vm]
    · change Valued.v (algebraMap ℚ (w.adicCompletion ℚ) _ - 1) ≤ _
      rw [← map_one (algebraMap ℚ (w.adicCompletion ℚ)), ← map_sub, val_alg]
      have e : ((Units.mk0 (m : ℚ) hm / Units.mk0 (n : ℚ) hn : ℚˣ) : ℚ) - 1 = ((3 : ℕ) : ℚ) * ((3 : ℕ) : ℚ) * t / n := by
        rw [Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0]
        push_cast
        rw [← ht']; field_simp
      rw [e, map_div₀, vn, div_one, map_mul, map_mul, hw3, exp_one_sq]
      exact (mul_le_mul' le_rfl (val_int_le _ t)).trans (by simp)
  have hram : ¬ X.UnrAt w := fun h => hc5 (by
    have hv : Valued.v ((toLoc w u : (w.adicCompletion ℚ)ˣ) : w.adicCompletion ℚ) = 1 :=
      (val_alg w _).trans (val_rat_one w (n := 4) (by rw [hw]; norm_num))
    have := h _ hv
    rwa [hloc _ _ hv, locU_single] at this)
  have hD1 : D ≠ 1 := fun h => hc5 (by
    have := hD 4 (by norm_num) (by norm_num)
    rw [h, MulChar.one_apply (by rw [ZMod.isUnit_iff_coprime]; norm_num), MonoidHom.inv_apply] at this
    have h2 : (ch (toLoc w u))⁻¹ = 1 := Units.ext this.symm
    exact inv_eq_one.1 h2)
  refine ⟨X, D, h3, hD1, ⟨w, hram⟩, DirichletCharacter.differentiable_LFunction hD1, fun s hs => ?_⟩
  rw [DirichletCharacter.LFunction_eq_LSeries D hs]
  have := (primesEquiv (R := 𝓞 ℚ)).hasProd_iff.2 (DirichletCharacter.LSeries_eulerProduct_hasProd D hs)
  refine this.congr_fun fun p => ?_
  by_cases hp : p = w
  · rw [hp]
    have h0 : D ((primesEquiv w : ℕ) : ZMod 9) = 0 := D.map_nonunit (by rw [hw, ZMod.isUnit_iff_coprime]; norm_num)
    simp only [eulerFactor, if_neg hram, h0, Function.comp_apply, zero_mul, sub_zero, inv_one]
  · have hun : X.UnrAt p := fun x hx => by
      rw [hloc p x hx, locU_of_supp (suppAt_single p x) (Ne.symm hp), map_one]
    have hne : ∀ q : HeightOneSpectrum (𝓞 ℚ), q ≠ p → ¬ (primesEquiv q : ℕ) ∣ (primesEquiv p : ℕ) := fun q hq h =>
      hq (primesEquiv.injective (Subtype.ext ((Nat.prime_dvd_prime_iff_eq (primesEquiv q).2 (primesEquiv p).2).1 h)))
    have hP0 : (((primesEquiv p : ℕ)) : ℚ) ≠ 0 := by exact_mod_cast (primesEquiv p).2.ne_zero
    let k : ℚˣ := Units.mk0 _ hP0
    have hk : X.loc p (toLoc p k) = X.val p := X.val_eq hun _ ((val_alg p _).trans (val_rat_self p))
    have hfin : ∀ q, locU q (finOf (Neutral.B1.diagUnits ℚ k / finIdele ℚ (single p (toLoc p k)))) =
        toLoc q k / locU q (single p (toLoc p k)) := fun q => by
      rw [map_div, map_div]; rfl
    have hmem : Neutral.B1.diagUnits ℚ k / finIdele ℚ (single p (toLoc p k)) ∈ unitI := mem_unitI.2 fun q => by
      refine (congrArg (fun y : (q.adicCompletion ℚ)ˣ => Valued.v (y : q.adicCompletion ℚ)) (hfin q)).trans ?_
      by_cases hq : q = p
      · subst hq; rw [locU_single, div_self']; simp
      · rw [locU_of_supp (suppAt_single p _) hq, div_one]
        exact (val_alg q _).trans (val_rat_one q (hne q hq))
    have h6 := h4 _ hmem
    rw [map_div, h5, MonoidHom.comp_apply, MonoidHom.comp_apply, hfin, locU_of_supp (suppAt_single p _) (Ne.symm hp), div_one,
      MonoidHom.one_apply, one_div] at h6
    have h7 : X.val p = (ch (toLoc w k))⁻¹ := by rw [← hk, ← h6, inv_inv]; rfl
    have h8 := hD _ hP0 (by rw [← hw]; exact hne w (Ne.symm hp))
    simp only [eulerFactor, if_pos hun, Function.comp_apply, absNorm_rat, h8, h7]
    rfl
end GlobalTheory.CMVal.ObjModel
