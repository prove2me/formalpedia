-- Prove2me | solution 1 for Formalism.MainNotions.N.CylinderCountFamily.badAt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:26:31.791859+00:00
-- url     : https://prove2.me/submissions/b21d1bf0-d84a-49e5-ae08-616734097b8e

import Definitions.hex_e6.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_FamilyStatementsLocal
import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Definitions.hex_c7.hex_2a.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_SqfCounts
import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e7.hex_b7.Thm_Formalism_MainNotions_FamilyNumericLemmas_cyl_univ
import Theorems.hex_93.hex_e1.Thm_Formalism_MainNotions_FamilyNumericLemmas_exp_neg_log_six_lt_one
import Theorems.hex_f3.hex_4d.Thm_Formalism_MainNotions_FamilyNumericLemmas_kF_mul
import Theorems.hex_eb.hex_11.Thm_Formalism_MainNotions_FamilyNumericLemmas_kF_nonneg
import Theorems.hex_c2.hex_84.Thm_Formalism_MainNotions_FamilyNumericLemmas_locShare_nonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_46.hex_01.Thm_Formalism_MainNotions_N_CuspidalLatticeIdempotents_r_ge_six
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.CylinderCountFamily
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.MainNotions.FamilyNumericLemmas Filter Topology Polynomial
namespace Formalism.MainNotions.N.CylinderCountFamily
theorem _root_.solution (D : D7) {Dall Dgood : ℕ} (A : AllRowsAt D Dall Dgood) (n₀ : ℕ) (Alev C₃ c₃ cb CL : ℝ) (hc : 0 < c₃)
    (h : Adm2At D A n₀ Alev C₃ c₃ cb CL) :
    ∃ (S0 : Finset (Tup D 0)) (S1 : Finset (Tup D 1)), (∀ t ∈ S0, ¬ goodAt D 0 t) ∧ (∀ t ∈ S1, ¬ goodAt D 1 t) ∧
      (Dall : ℝ) - (Dgood : ℝ) ≤ kF c₃ * (locShare D A.eVec 0 S0 + locShare D A.eVec 1 S1) * (Dall : ℝ) := by
  classical
  obtain ⟨h1, hL, ⟨hT3a, hinj, hgood⟩, ⟨b, hh, hSC, hgap, hC, hf, hb, hpos⟩, -⟩ := h

  have hcount : ∀ (k : Fin 2) (S : Set (Tup D k)),
      |(A.dimT (cyl D k S) : ℝ) -
          A.B.I.Dstar (Formalism.MainNotions.PlaceDegreeData.fdegAll A.B.I A.B.σ A.B.w) A.B.μf A.B.fund (A.eT (cyl D k S))| ≤
        Real.exp (-c₃ * (A.B.I.n : ℝ) * (A.B.I.f : ℝ) * Real.log (A.B.I.n : ℝ)) *
          A.B.I.Dstar (Formalism.MainNotions.PlaceDegreeData.fdegAll A.B.I A.B.σ A.B.w) A.B.μf A.B.fund (A.eT (cyl D k S)) := fun k S =>
    h1 A.B.I b A.B.lam A.B.g (D.host.g (1 - k)) (A.eT (cyl D k S)) A.B.H A.B.σ A.B.w A.B.Hs A.B.σs A.B.tens A.B.μf
      A.B.fund A.B.R (A.ReT (cyl D k S)) hh (hSC k S).1 (hSC k S).2 hgap hC hf hb
  set dS := A.B.I.Dstar (Formalism.MainNotions.PlaceDegreeData.fdegAll A.B.I A.B.σ A.B.w) A.B.μf A.B.fund A.B.e with hdS
  set ε := Real.exp (-c₃ * (A.B.I.n : ℝ) * (A.B.I.f : ℝ) * Real.log (A.B.I.n : ℝ)) with hε

  have hDS : ∀ (k : Fin 2) (S : Finset (Tup D k)),
      A.B.I.Dstar (Formalism.MainNotions.PlaceDegreeData.fdegAll A.B.I A.B.σ A.B.w) A.B.μf A.B.fund (A.eT (cyl D k (S : Set (Tup D k)))) =
        dS * locShare D A.eVec k S := by
    intro k S
    simp only [hdS, Formalism.MainNotions.S.AutInst.Dstar, locShare]
    rw [A.eT_one k S]
    ring

  have hn : (6 : ℝ) ≤ (A.B.I.n : ℝ) := by
    rw [A.n_eq]; exact_mod_cast Formalism.MainNotions.N.CuspidalLatticeIdempotents.r_ge_six D
  have hf1 : (1 : ℝ) ≤ (A.B.I.f : ℝ) := by
    rw [A.f_eq]
    have : 1 ≤ D.R.f := by
      show 1 ≤ 2 * D.R.ord
      have := D.R.ord_pos
      omega
    exact_mod_cast this
  have hlog6 : Real.log 6 ≤ Real.log (A.B.I.n : ℝ) := Real.log_le_log (by norm_num) hn
  have hlog6p : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hεle : ε ≤ Real.exp (-(c₃ * Real.log 6)) := by
    rw [hε]
    apply Real.exp_le_exp.mpr
    have hnf : (1 : ℝ) ≤ (A.B.I.n : ℝ) * (A.B.I.f : ℝ) := by nlinarith
    have : Real.log 6 ≤ (A.B.I.n : ℝ) * (A.B.I.f : ℝ) * Real.log (A.B.I.n : ℝ) := by nlinarith
    nlinarith
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hε1 : ε < 1 := lt_of_le_of_lt hεle (exp_neg_log_six_lt_one hc)

  have hdimU : A.dimT (cyl D 0 Set.univ) = Dall := by
    rw [hT3a]
    have hall : ∀ τ : Fin Dall, (fun k => A.labAll k τ) ∈ cyl D 0 Set.univ := fun τ => by simp [cyl]
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card, Fintype.card_fin]
  have hU := hcount 0 Set.univ
  rw [hdimU, cyl_univ, A.eT_univ] at hU
  have hDall : (1 - ε) * dS ≤ (Dall : ℝ) := by
    have := (abs_le.mp hU).1
    nlinarith
  have hDallpos : 0 < (Dall : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) hpos) hDall

  let Sk : (k : Fin 2) → Finset (Tup D k) := fun k =>
    (Finset.univ.filter fun τ : Fin Dall => ¬ goodAt D k (A.labAll k τ)).image fun τ => A.labAll k τ
  have hSk : ∀ k, ∀ t ∈ Sk k, ¬ goodAt D k t := by
    intro k t ht
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp hτ).2
  have hmem : ∀ (k : Fin 2) (τ : Fin Dall),
      (fun k => A.labAll k τ) ∈ cyl D k ((Sk k : Finset (Tup D k)) : Set (Tup D k)) ↔ ¬ goodAt D k (A.labAll k τ) := by
    intro k τ
    constructor
    · intro hτ; exact hSk k _ hτ
    · intro hτ
      show A.labAll k τ ∈ ((Sk k : Finset (Tup D k)) : Set (Tup D k))
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩, rfl⟩)
  have hdimK : ∀ k, A.dimT (cyl D k ((Sk k : Finset (Tup D k)) : Set (Tup D k))) =
      (Finset.univ.filter fun τ : Fin Dall => ¬ goodAt D k (A.labAll k τ)).card := by
    intro k
    rw [hT3a, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun τ => by rw [hmem k τ]; simp))

  have hDrows : (Finset.univ.filter fun τ : Fin Dall => D.ntypes.goodTuple (fun k => A.labAll k τ)).card =
      Dgood := by
    have : (Finset.univ.filter fun τ : Fin Dall => D.ntypes.goodTuple (fun k => A.labAll k τ)) =
        Finset.univ.image A.inc := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rw [hgood τ]
      simp [Set.mem_range]
    rw [this, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hbad : Dall - Dgood ≤
      (Finset.univ.filter fun τ : Fin Dall => ¬ goodAt D 0 (A.labAll 0 τ)).card +
      (Finset.univ.filter fun τ : Fin Dall => ¬ goodAt D 1 (A.labAll 1 τ)).card := by
    have hsub : (Finset.univ : Finset (Fin Dall)) ⊆
        ((Finset.univ.filter fun τ : Fin Dall => D.ntypes.goodTuple (fun k => A.labAll k τ)) ∪
          (Finset.univ.filter fun τ : Fin Dall => ¬ goodAt D 0 (A.labAll 0 τ))) ∪
        (Finset.univ.filter fun τ : Fin Dall => ¬ goodAt D 1 (A.labAll 1 τ)) := by
      intro τ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hg : D.ntypes.goodTuple (fun k => A.labAll k τ)
      · exact Or.inl (Or.inl hg)
      · by_contra hc
        push_neg at hc
        apply hg
        intro k
        fin_cases k
        · exact hc.1.2
        · exact hc.2
    have := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [Finset.card_univ, Fintype.card_fin, hDrows] at this
    omega

  have hK : ∀ k, ((Finset.univ.filter fun τ : Fin Dall => ¬ goodAt D k (A.labAll k τ)).card : ℝ) ≤
      (1 + ε) * (dS * locShare D A.eVec k (Sk k)) := by
    intro k
    have h := hcount k ((Sk k : Finset (Tup D k)) : Set (Tup D k))
    rw [hdimK k, hDS k (Sk k)] at h
    have := (abs_le.mp h).2
    nlinarith
  refine ⟨Sk 0, Sk 1, hSk 0, hSk 1, ?_⟩
  have hl0 := locShare_nonneg D A.eVec CL hL 0 (Sk 0)
  have hl1 := locShare_nonneg D A.eVec CL hL 1 (Sk 1)
  set L := locShare D A.eVec 0 (Sk 0) + locShare D A.eVec 1 (Sk 1) with hLdef
  have hL0 : 0 ≤ L := by linarith
  have hDle : Dgood ≤ Dall := by
    rw [← hDrows]; exact (Finset.card_filter_le _ _).trans (by simp)
  have hbadR : (Dall : ℝ) - (Dgood : ℝ) ≤ (1 + ε) * dS * L := by
    have hcast : ((Dall - Dgood : ℕ) : ℝ) = (Dall : ℝ) - (Dgood : ℝ) := by
      push_cast [hDle]; ring
    have hb : ((Dall - Dgood : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun τ : Fin Dall => ¬ goodAt D 0 (A.labAll 0 τ)).card : ℝ) +
        ((Finset.univ.filter fun τ : Fin Dall => ¬ goodAt D 1 (A.labAll 1 τ)).card : ℝ) := by
      exact_mod_cast hbad
    rw [hcast] at hb
    have := hK 0
    have := hK 1
    rw [hLdef]; nlinarith

  have hkf := kF_mul hc
  have hkf0 := kF_nonneg hc
  have hstep : (1 + ε) * dS * L ≤ kF c₃ * L * (Dall : ℝ) := by
    have h1' : (1 + ε) ≤ kF c₃ * (1 - ε) := by nlinarith
    have h2' : kF c₃ * L * ((1 - ε) * dS) ≤ kF c₃ * L * (Dall : ℝ) :=
      mul_le_mul_of_nonneg_left hDall (mul_nonneg hkf0 hL0)
    have h3 := mul_le_mul_of_nonneg_right h1' (mul_nonneg hpos.le hL0)
    calc (1 + ε) * dS * L = (1 + ε) * (dS * L) := by ring
      _ ≤ kF c₃ * (1 - ε) * (dS * L) := h3
      _ = kF c₃ * L * ((1 - ε) * dS) := by ring
      _ ≤ kF c₃ * L * (Dall : ℝ) := h2'
  have hfin : (Dall : ℝ) - (Dgood : ℝ) ≤ kF c₃ * L * (Dall : ℝ) := by linarith
  exact hfin
end Formalism.MainNotions.N.CylinderCountFamily
