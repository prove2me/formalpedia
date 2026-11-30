-- Prove2me | solution 1 for GlobalTheory.HarmRowDegree.casimir_value_pad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:37:13.577388+00:00
-- url     : https://prove2.me/submissions/01026c08-27fa-42fb-ba64-b52b5f9417e4

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_f5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumRowDegreeEqOfHarmonicHighestCasimir
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_0f.hex_59.Thm_GlobalTheory_Harm_mixedWeight_apply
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
attribute [local simp] GlobalTheory.Capelli.polar_apply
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
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
namespace GlobalTheory.HarmRowDegree
open GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
private theorem sum_range_eq_sum_range_of_eventually_zero {n p : ℕ} (F : ℕ → ℤ) (hn : ∀ j, n ≤ j → F j = 0)
    (hp : ∀ j, p ≤ j → F j = 0) : ∑ j ∈ Finset.range n, F j = ∑ j ∈ Finset.range p, F j := by
  rcases le_total n p with h | h
  · exact Finset.sum_subset (Finset.range_mono h) fun j _ hj => hn j (by simpa using hj)
  · exact (Finset.sum_subset (Finset.range_mono h) fun j _ hj => hp j (by simpa using hj)).symm
private theorem casimir_sum_pad_eq_sum_range {n p : ℕ} (a : Fin p → ℕ) (ha : ∀ i : Fin p, n ≤ i → a i = 0) :
    ∑ i : Fin p, (a i : ℤ) * (a i + p - 1 - 2 * (i : ℕ)) + ((n : ℤ) - p) * ∑ i, (a i : ℤ) =
      ∑ j ∈ Finset.range n, (if h : j < p then (a ⟨j, h⟩ : ℤ) else 0) *
        ((if h : j < p then (a ⟨j, h⟩ : ℤ) else 0) + n - 1 - 2 * (j : ℤ)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [sum_range_eq_sum_range_of_eventually_zero (p := p) _ ?_ ?_]
  · rw [← Fin.sum_univ_eq_sum_range (fun j => (if h : j < p then (a ⟨j, h⟩ : ℤ) else 0) *
      ((if h : j < p then (a ⟨j, h⟩ : ℤ) else 0) + n - 1 - 2 * (j : ℤ))) p]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.is_lt, dite_true, Fin.eta]
    ring
  · intro j hj
    by_cases h : j < p
    · simp [h, ha ⟨j, h⟩ hj]
    · simp [h]
  · intro j hj
    simp [not_lt.mpr hj]
private theorem casimir_sum_sub_reverse_eq_add_sum_range (n : ℕ) (A B : ℕ → ℤ) :
    ∑ k : Fin n, (A k - B (n - 1 - k)) * (A k - B (n - 1 - k) + n - 1 - 2 * ((k : ℕ) : ℤ)) +
        2 * ∑ k : Fin n, A k * B (n - 1 - k) =
      ∑ j ∈ Finset.range n, A j * (A j + n - 1 - 2 * (j : ℤ)) +
        ∑ j ∈ Finset.range n, B j * (B j + n - 1 - 2 * (j : ℤ)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (A j - B (n - 1 - j)) *
      (A j - B (n - 1 - j) + n - 1 - 2 * (j : ℤ))) n,
    Fin.sum_univ_eq_sum_range (fun j => A j * B (n - 1 - j)) n]
  rw [← Finset.sum_range_reflect (fun j => B j * (B j + n - 1 - 2 * (j : ℤ))) n]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have e : ((n - 1 - j : ℕ) : ℤ) = (n : ℤ) - 1 - j := by omega
  rw [e]
  ring
end GlobalTheory.HarmRowDegree
end

set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.HarmRowDegree
open GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
namespace GlobalTheory.HarmRowDegree
theorem _root_.solution {n p q : ℕ} (a : Fin p → ℕ) (b : Fin q → ℕ)
    (ha : ∀ i : Fin p, n ≤ i → a i = 0) (hb : ∀ i : Fin q, n ≤ i → b i = 0) :
    (∑ i : Fin p, (a i : ℤ) * (a i + p - 1 - 2 * (i : ℕ)) + ((n : ℤ) - p) * ∑ i, (a i : ℤ)) +
      (∑ i : Fin q, (b i : ℤ) * (b i + q - 1 - 2 * (i : ℕ)) + ((n : ℤ) - q) * ∑ i, (b i : ℤ)) =
    ∑ k : Fin n, mixedWeight n a b k * (mixedWeight n a b k + n - 1 - 2 * (k : ℕ)) +
      2 * ∑ k : Fin n, (if h : (k : ℕ) < p then (a ⟨k, h⟩ : ℤ) else 0) *
        (if h : n - 1 - (k : ℕ) < q then (b ⟨n - 1 - k, h⟩ : ℤ) else 0) := by
  rw [casimir_sum_pad_eq_sum_range a ha, casimir_sum_pad_eq_sum_range b hb]
  simp only [mixedWeight_apply]
  exact (casimir_sum_sub_reverse_eq_add_sum_range n (fun j => if h : j < p then (a ⟨j, h⟩ : ℤ) else 0)
    (fun j => if h : j < q then (b ⟨j, h⟩ : ℤ) else 0)).symm
end GlobalTheory.HarmRowDegree
