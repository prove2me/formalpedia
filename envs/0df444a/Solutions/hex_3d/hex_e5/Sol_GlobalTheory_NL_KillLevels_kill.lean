-- Prove2me | solution 1 for GlobalTheory.NL.KillLevels.kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:24:35.721047+00:00
-- url     : https://prove2.me/submissions/5b9cd5a5-5fa9-4799-9fee-d49ca839e02b

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqStdPowerSeriesAtZero
import Definitions.hex_d1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNIffExpansionStatement
import Definitions.hex_7f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNInvQPowGammaStableStatement
import Definitions.hex_60.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesTwistedScalingTriangularLaurentStatement
import Definitions.hex_92.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdGammaSubJumpUnitsAnnihilatesQuotient
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.KillLevels
namespace GlobalTheory.NL.KillLevels
theorem _root_.solution {β α M R : Type} [DecidableEq β] [Semiring R] [AddCommMonoid M] [Module R M]
    (Sub : ℤ → Submodule R M) (y : ℕ) (S : α → Prop) (E : α → ℤ → M)
    (c : ℤ → β) (hc : Function.Injective c)
    (P : Finset β → α → α) (op : β → α → α)
    (hP0 : ∀ x, P ∅ x = x)
    (hP : ∀ A d x, d ∈ A → P A x = P (A.erase d) (op d x))
    (hS : ∀ d x, S x → S (op d x))
    (hE : ∀ x, S x → ∀ j, E x j ∈ Sub j)
    (hstep : ∀ d x k, S x → (∀ j < k, E x j ∈ Sub (j - y)) →
      (∀ j < k, E (op d x) j ∈ Sub (j - y)) ∧ (d = c k → E (op d x) k ∈ Sub (k - y))) :
    ∀ A x k, S x → (∀ j < k, E x j ∈ Sub (j - y)) →
      (∀ k', k ≤ k' → ¬ Sub k' ≤ Sub (k' - y) → c k' ∈ A) → ∀ j, E (P A x) j ∈ Sub (j - y) := by
  have hins : ∀ A d x, d ∉ A → P (insert d A) x = P A (op d x) := fun A d x hd => by
    rw [hP (insert d A) d x (Finset.mem_insert_self d A), Finset.erase_insert hd]
  have pres : ∀ A x k, S x → (∀ j < k, E x j ∈ Sub (j - y)) →
      S (P A x) ∧ ∀ j < k, E (P A x) j ∈ Sub (j - y) := by
    intro A
    refine Finset.induction_on A ?_ ?_
    · intro x k hx hk
      rw [hP0]
      exact ⟨hx, hk⟩
    · intro d A hd ih x k hx hk
      rw [hins A d x hd]
      exact ih _ k (hS d x hx) (hstep d x k hx hk).1
  have nobad : ∀ A x k, S x → (∀ j < k, E x j ∈ Sub (j - y)) →
      (∀ k', k ≤ k' → Sub k' ≤ Sub (k' - y)) → ∀ j, E (P A x) j ∈ Sub (j - y) := by
    intro A x k hx hk hgood j
    obtain ⟨hS', hk'⟩ := pres A x k hx hk
    by_cases hj : j < k
    · exact hk' j hj
    · exact hgood j (not_lt.1 hj) (hE _ hS' j)
  suffices H : ∀ n : ℕ, ∀ A : Finset β, A.card ≤ n → ∀ x k, S x → (∀ j < k, E x j ∈ Sub (j - y)) →
      (∀ k', k ≤ k' → ¬ Sub k' ≤ Sub (k' - y) → c k' ∈ A) → ∀ j, E (P A x) j ∈ Sub (j - y) from
    fun A => H _ A le_rfl
  intro n
  induction n with
  | zero =>
    intro A hA x k hx hk hbad
    by_cases hex : ∃ k', k ≤ k' ∧ ¬ Sub k' ≤ Sub (k' - y)
    · obtain ⟨k', h1, h2⟩ := hex
      have h3 := hbad k' h1 h2
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hA)] at h3
      simp at h3
    · push Not at hex
      exact nobad A x k hx hk hex
  | succ n ih =>
    intro A hA x k hx hk hbad
    classical
    by_cases hex : ∃ m : ℕ, ¬ Sub (k + m) ≤ Sub (k + m - y)
    · have hm0 : ¬ Sub (k + (Nat.find hex : ℕ)) ≤ Sub (k + (Nat.find hex : ℕ) - y) := Nat.find_spec hex
      have hmin : ∀ m < Nat.find hex, Sub (k + m) ≤ Sub (k + m - y) :=
        fun m hm => not_not.1 (Nat.find_min hex hm)
      have hla : ∀ j < k + (Nat.find hex : ℕ), E x j ∈ Sub (j - y) := by
        intro j hj
        by_cases hjk : j < k
        · exact hk j hjk
        · have e : j = k + ((j - k).toNat : ℕ) := by omega
          have h1 := hmin (j - k).toNat (by omega)
          rw [← e] at h1
          exact h1 (hE x hx j)
      have hca : c (k + (Nat.find hex : ℕ)) ∈ A := hbad _ (by omega) hm0
      have hla' : ∀ j < k + (Nat.find hex : ℕ) + 1,
          E (op (c (k + (Nat.find hex : ℕ))) x) j ∈ Sub (j - y) := by
        intro j hj
        rcases lt_or_eq_of_le (Int.lt_add_one_iff.1 hj) with h | h
        · exact (hstep _ x _ hx hla).1 j h
        · rw [h]; exact (hstep _ x _ hx hla).2 rfl
      rw [hP A _ x hca]
      refine ih (A.erase _) ?_ _ _ (hS _ x hx) hla' ?_
      · have := Finset.card_erase_of_mem hca
        omega
      · intro k' hk' hb
        refine Finset.mem_erase.2 ⟨fun he => ?_, hbad k' (by omega) hb⟩
        have := hc he
        omega
    · push Not at hex
      refine nobad A x k hx hk fun k' hk' => ?_
      have h1 := hex (k' - k).toNat
      rwa [show k + (((k' - k).toNat : ℕ) : ℤ) = k' by omega] at h1
end GlobalTheory.NL.KillLevels
