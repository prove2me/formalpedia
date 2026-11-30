-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaScoreScan.next
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T16:10:05.518169+00:00
-- url     : https://prove2.me/submissions/c1bc2773-0e24-45bd-82d1-a73ca6253b9e

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_c9.hex_09.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaSeedCandidate
import Definitions.hex_54.hex_f4.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaScoreScan
import Theorems.hex_18.hex_aa.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaScoreScan_KeepInputs_trans
import Theorems.hex_43.hex_22.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaScoreScan_cell_lt
import Theorems.hex_60.hex_69.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaScoreScan_cell_ge
import Theorems.hex_b4.hex_8d.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaScoreScan_cell_ne
import Theorems.hex_1a.hex_19.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaScoreScan_cell_protected_ne
import Theorems.hex_c6.hex_49.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaScoreScan_store_other
import Theorems.hex_4a.hex_a5.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaScoreScan_store_read
import Theorems.hex_48.hex_55.Thm_Light_Ends_store


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaScoreScan
open LightWeightedGlobalControllerFactory LightWeightedGlobalSeedScoreFactory
open WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate
set_option maxHeartbeats 2000000
variable {p r : ℕ} [Fact p.Prime]
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaScoreScan
theorem _root_.solution {I : Input} {A : Inputs} {D : Family (config p r I A 0)}
    {K i : ℕ} {μ ν ξ : ℕ→ℤ} (hcapacity : 106 ≤ I.capacity) (hi : i < I.capacity)
    (h : Invariant I (values D K) μ i ν) (done : (D.candidate i).Done K ν ξ) :
    Invariant I (values D K) μ (i+1) ξ := by
  obtain ⟨ζ,hkeep,rfl⟩ := done
  change Invariant I (values D K) μ (i+1) (store I i (values D K i) ζ)
  constructor
  · intro x hx
    rw [store_other (fun c hc => cell_protected_ne hc hi hx)]
    exact (hkeep x hx.2.1 hx.2.2).trans (h.1 x hx)
  · intro j hj c
    by_cases hji : j=i
    · subst j
      exact store_read hi _ _ c
    · have hjlt : j < i := by omega
      rw [store_other (fun d _ => cell_ne (lt_trans hjlt hi) hi (Or.inr hji))]
      have hbelow : cell I c j < addr I.free I.capacity 16 := by
        have hh := cell_lt (I:=I) (c:=c.val) (lt_trans hjlt hi)
        have hm := Nat.mul_le_mul_right I.capacity (show 10+c.val ≤ 16 by omega)
        unfold addr at *
        omega
      have hheader : cell I c j ≠ addr I.free I.capacity 1+104 := by
        have hh := cell_ge I c.val j
        unfold addr at *
        have hm : 1*I.capacity ≤ (9+c.val)*I.capacity := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      rw [hkeep _ hbelow hheader]
      exact h.2 j hjlt c
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalArenaScoreScan
