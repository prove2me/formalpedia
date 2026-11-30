-- Prove2me | solution 1 for GlobalTheory.SuperconnLinear.superconn_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:48:09.986666+00:00
-- url     : https://prove2.me/submissions/6d0315d9-b136-4c8c-95bb-138dab441b57

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFinsetLinear
import Theorems.hex_25.hex_8f.Thm_GlobalTheory_SuperconnLinear_superconn_add
import Theorems.hex_1d.hex_b3.Thm_GlobalTheory_SuperconnLinear_superconn_smul
import Theorems.hex_18.hex_9a.Thm_GlobalTheory_SuperconnLinear_superconn_zero
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.mem_prodLpLattice



set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SuperconnLinear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
  (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
variable {F G : Pt E g → Ext (n + n + g)} {P : Pt E g}
namespace GlobalTheory.SuperconnLinear
theorem _root_.solution (u : ℝ) {ι : Type} (s : Finset ι) (a : ι → ℂ)
    (F : ι → Pt E g → Ext (n + n + g)) (P : Pt E g) (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) P) :
    superconn τ h β u (fun Q => ∑ i ∈ s, a i • F i Q) P = ∑ i ∈ s, a i • superconn τ h β u (F i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using superconn_zero τ h β u P
  | insert j s hj ih =>
    have hF' : ∀ i ∈ s, DifferentiableAt ℝ (F i) P := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hd : DifferentiableAt ℝ (fun Q => ∑ i ∈ s, a i • F i Q) P :=
      DifferentiableAt.fun_sum fun i hi => (hF' i hi).const_smul (a i)
    simp only [Finset.sum_insert hj]
    rw [superconn_add τ h β u (F := fun Q => a j • F j Q)
      (show DifferentiableAt ℝ (fun Q => a j • F j Q) P from
        (hF j (Finset.mem_insert_self j s)).const_smul (a j)) hd,
      superconn_smul τ h β u (hF j (Finset.mem_insert_self j s)), ih hF']
end GlobalTheory.SuperconnLinear
