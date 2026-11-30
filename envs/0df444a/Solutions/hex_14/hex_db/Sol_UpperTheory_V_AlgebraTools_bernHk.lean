-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.bernHk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:44:43.234176+00:00
-- url     : https://prove2.me/submissions/d9898bd8-60c9-4411-a617-1558c5b071b7

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_d0.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HkDefs
import Definitions.hex_29.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwUnitHk
import Definitions.hex_45.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwThetaEx
import Definitions.hex_7a.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwBernRel
import Definitions.hex_bc.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwSimpleQuad
import Definitions.hex_3c.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwPermMul
import Definitions.hex_cf.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomMul
import Definitions.hex_2f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkNorm
import Definitions.hex_a4.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwBernHk
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
import Theorems.hex_d4.hex_41.Thm_UpperTheory_V_AlgebraTools_Hk_Bern_rel_of_quad
import Theorems.hex_4e.hex_44.Thm_UpperTheory_V_AlgebraTools_bernRel
import Theorems.hex_9a.hex_af.Thm_UpperTheory_V_AlgebraTools_heckePairIwC
import Theorems.hex_8b.hex_55.Thm_UpperTheory_V_AlgebraTools_hkNorm
import Theorems.hex_11.hex_8c.Thm_UpperTheory_V_AlgebraTools_permMul
import Theorems.hex_54.hex_85.Thm_UpperTheory_V_AlgebraTools_simpleQuad
import Theorems.hex_8b.hex_6d.Thm_UpperTheory_V_AlgebraTools_thetaEx
import Theorems.hex_1f.hex_61.Thm_UpperTheory_V_AlgebraTools_unitHk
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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


section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
namespace UpperTheory.V.AlgebraTools
private theorem exists_algHom_of_comm {σ A H : Type} [CommRing A] [Ring H] [Algebra A H] (y : σ → H)
    (hy : ∀ i j, y i * y j = y j * y i) :
    ∃ th : MvPolynomial σ A →ₐ[A] H, ∀ i, th (MvPolynomial.X i) = y i := by
  have hc : ∀ a ∈ Set.range y, ∀ b ∈ Set.range y, a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hy i j
  have : IsMulCommutative (Algebra.adjoin A (Set.range y)) := Algebra.isMulCommutative_adjoin A hc
  letI : CommRing (Algebra.adjoin A (Set.range y)) :=
    { (inferInstance : Ring (Algebra.adjoin A (Set.range y))) with mul_comm := fun a b => this.is_comm.comm a b }
  refine ⟨(Algebra.adjoin A (Set.range y)).val.comp
    (MvPolynomial.aeval fun i => ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), fun i => ?_⟩
  simp
private theorem anti_fund' (n m : ℕ) : Antitone (fund n m) := by
  intro i j hij
  have : (i : ℕ) ≤ j := hij
  simp only [fund]
  split_ifs <;> omega
private theorem dom_pw' {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
    {x : kˣ} (hx : IsUnif x) {c : Fin n → ℤ} (hc : Antitone c) : Dom fun i => x ^ c i := by
  obtain ⟨p, -, hp⟩ := hx
  intro i j hij
  have h1 : valuation k (x : k) ≤ 1 := by rw [← hp]; exact p.2
  have h0 : 0 < valuation k (x : k) := by simp [zero_lt_iff]
  simp only [Units.val_zpow_eq_zpow_val, map_zpow₀]
  exact zpow_le_zpow_right_of_le_one₀ h0 h1 (hc hij)
private theorem single_mul_fund {G : Type} [CommGroup G] {n : ℕ} (x : G) (i : Fin n) :
    (Pi.mulSingle i x * fun l => x ^ fund n i l : Fin n → G) = fun l => x ^ fund n ((i : ℕ) + 1) l := by
  ext l
  by_cases h : l = i
  · subst h
    simp [fund]
  · have h' : (l : ℕ) ≠ i := fun e => h (Fin.ext e)
    have : fund n ((i : ℕ) + 1) l = fund n i l := by
      simp only [fund]
      split_ifs <;> omega
    simp [Pi.mulSingle_eq_of_ne h, this]
private theorem abs_bern {n : ℕ} {A E G : Type} [CommRing A] [Ring E] [Algebra A E] [CommGroup G] (S : Subalgebra A E)
    (q : A) (hq : IsUnit q) (T : Equiv.Perm (Fin n) → S) (D : ℕ → S) (θ : G →* Eˣ) (s : Fin n → G) (d : ℕ → G)
    (hsd : ∀ i : Fin n, s i * d i = d ((i : ℕ) + 1)) (hval : ∀ m, (D m : E) = θ (d m)) (hD : ∀ m, IsUnit (D m))
    (h1 : (T 1 : E) = 1)
    (hmul : ∀ a b : Fin n, a.val + 1 = b.val → ∀ w : Equiv.Perm (Fin n), w⁻¹ a < w⁻¹ b →
      (T (Equiv.swap a b) : E) * T w = T (Equiv.swap a b * w))
    (hsq : ∀ a b : Fin n, a.val + 1 = b.val →
      (T (Equiv.swap a b) : E) * T (Equiv.swap a b) = (q - 1) • (T (Equiv.swap a b) : E) + q • 1)
    (hb : ∀ a b : Fin n, a.val + 1 = b.val →
      (θ (s a) : E) = T (Equiv.swap a b) * (θ (s b) : E) * T (Equiv.swap a b) ∧
        ∀ l : Fin n, l ≠ a → l ≠ b → Commute (T (Equiv.swap a b) : E) (θ (s l) : E)) :
    ∃ b : Hk.Bern n q S, (∀ w, b.T w = T w) ∧
      ∀ i : Fin n, b.th (MvPolynomial.X i) * D i = (q ^ (i : ℕ)) • D ((i : ℕ) + 1) := by
  have hy : ∀ i : Fin n, ∃ y : S, (y : E) = θ (s i) := by
    intro i
    obtain ⟨u, hu⟩ := hD i
    refine ⟨D ((i : ℕ) + 1) * (u⁻¹ : Sˣ), ?_⟩
    apply (θ (d i)).isUnit.mul_right_cancel
    rw [← Units.val_mul, ← map_mul, hsd, ← hval, ← hval, ← hu, ← MulMemClass.coe_mul, mul_assoc,
      Units.inv_mul, mul_one]
  choose y hy using hy
  obtain ⟨th, hth⟩ := exists_algHom_of_comm (A := A) (fun i : Fin n => (q ^ (i : ℕ)) • y i) (by
    intro i j
    have : y i * y j = y j * y i := by
      apply Subtype.ext
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, hy, hy, ← Units.val_mul, ← map_mul, mul_comm, map_mul, Units.val_mul]
    simp only [smul_mul_assoc, mul_smul_comm, this]
    rw [smul_comm])
  have hsq' : ∀ a b : Fin n, a.val + 1 = b.val →
      T (Equiv.swap a b) * T (Equiv.swap a b) = (q - 1) • T (Equiv.swap a b) + q • 1 := fun a b hab =>
    Subtype.ext (hsq a b hab)
  have hrel : ∀ a b : Fin n, a.val + 1 = b.val →
      T (Equiv.swap a b) * th (MvPolynomial.X b) * T (Equiv.swap a b) = q • th (MvPolynomial.X a) := by
    intro a b hab
    have h : T (Equiv.swap a b) * y b * T (Equiv.swap a b) = y a := by
      apply Subtype.ext
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, hy, hy]
      exact (hb a b hab).1.symm
    rw [hth, hth, mul_smul_comm, smul_mul_assoc, h, smul_smul, ← hab, pow_succ']
  refine ⟨{ th := th
            T := T
            T_one := Subtype.ext h1
            T_mul := fun a b hab w hw => Subtype.ext (hmul a b hab w hw).symm
            T_sq := hsq'
            comm := fun a b hab j ha hb' => ?_
            relA := fun a b hab => (Hk.Bern.rel_of_quad hq _ _ _ (hsq' a b hab) (hrel a b hab)).1
            relB := fun a b hab => (Hk.Bern.rel_of_quad hq _ _ _ (hsq' a b hab) (hrel a b hab)).2 },
    fun w => rfl, fun i => ?_⟩
  · have h : T (Equiv.swap a b) * y j = y j * T (Equiv.swap a b) := by
      apply Subtype.ext
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, hy]
      exact ((hb a b hab).2 j ha hb').eq
    rw [hth, mul_smul_comm, smul_mul_assoc, h]
  · change th _ * _ = _
    rw [hth, smul_mul_assoc]
    congr 1
    apply Subtype.ext
    rw [MulMemClass.coe_mul, hy, hval, hval, ← Units.val_mul, ← map_mul, hsd]
end UpperTheory.V.AlgebraTools
end

set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (A : Type) [CommRing A] (x : kˣ), IsUnif x → IsUnit (resCard k : A) → ∃ b : UpperTheory.V.AlgebraTools.Hk.Bern n (resCard k : A) (HkAlg A (iwC k n ⊤)), (∀ w, b.T w = hT A (iwC k n ⊤) (pm k n w)) ∧ ∀ i : Fin n, b.th (MvPolynomial.X i) * hT A (iwC k n ⊤) (pw x (fund n i)) = ((resCard k : A) ^ (i : ℕ)) • hT A (iwC k n ⊤) (pw x (fund n ((i : ℕ) + 1))) := by
  intro k _ _ _ _ n A _ x hx hq
  refine (thetaEx k n ⊤ A _ (permRep A (iwC k n ⊤)) hq).exists.elim fun θ hθ => ?_
  have hd : ∀ m, Dom fun i : Fin n => x ^ fund n m i := fun m => dom_pw' hx (anti_fund' n m)
  have h1 : hk (permRep A (iwC k n ⊤)) (iwC k n ⊤) (pm k n 1) = 1 := by
    rw [map_one]
    exact (hkNorm A _ _ (permRep A (iwC k n ⊤)) _ 1 (heckePairIwC k n ⊤).1 (one_mem _)).2.1
  have h := abs_bern (HkAlg A (iwC k n ⊤)) (resCard k : A) hq (fun w => hT A (iwC k n ⊤) (pm k n w))
    (fun m => hT A (iwC k n ⊤) (pw x (fund n m))) θ (fun i => Pi.mulSingle i x) (fun m i => x ^ fund n m i)
    (single_mul_fund x) (fun m => (hθ _ (hd m)).symm) (fun m => (unitHk k n A hq).2 _ (hd m)) h1
    (fun a b hab w hw => permMul k n ⊤ A _ (permRep A (iwC k n ⊤)) w a b hab.symm hw)
    (fun a b hab => (simpleQuad k n ⊤ A _ (permRep A (iwC k n ⊤)) a b hab.symm).2 rfl)
    (fun a b hab => bernRel k n A _ (permRep A (iwC k n ⊤)) x hx hq θ hθ a b hab.symm)
  exact h
end UpperTheory.V.AlgebraTools
