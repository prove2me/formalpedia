-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.superconn_isometry_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:40.152402+00:00
-- url     : https://prove2.me/submissions/b14fcda2-5434-49bb-903a-8b2d173b0440

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_12.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometry
import Theorems.hex_71.hex_50.Thm_GlobalTheory_TorsionForm_Gauge_dholo_dbar_smul_holomorphic
import Theorems.hex_1c.hex_64.Thm_GlobalTheory_TorsionForm_Gauge_connection_isometry_smul
import Theorems.hex_09.hex_c3.Thm_GlobalTheory_TorsionForm_Gauge_connForm_smul
import Theorems.hex_00.hex_cc.Thm_GlobalTheory_TorsionForm_Gauge_contr_smul
import Theorems.hex_c3.hex_b1.Thm_GlobalTheory_TorsionForm_Gauge_wedge_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open Filter Topology Set
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.Gauge
theorem _root_.solution (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (g n : ℕ)
    (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (h h' : Pt E g → ℝ) (φ : Pt E g → ℂ)
    (β : Fin n → E) (u : ℝ) (s : Pt E g → Ext (n + n + g)) (P : Pt E g) (hB : IsOpen B)
    (hP : P ∈ cov B g) (hφd : DifferentiableOn ℂ φ (cov B g)) (hφ0 : ∀ Q ∈ cov B g, φ Q ≠ 0)
    (hh0 : ∀ Q ∈ cov B g, 0 < h Q) (hh : DifferentiableAt ℝ h P) (hiso : IsIsometry B h h' φ)
    (hs : DifferentiableAt ℝ s P) :
    superconn τ h' β u (fun Q => φ Q • s Q) P = φ P • superconn τ h β u s P := by
  have hφ : DifferentiableAt ℂ φ P := hφd.differentiableAt ((hB.prod isOpen_univ).mem_nhds hP)
  have e1 : ∀ v, pointDifference h' (fun Q => φ Q • s Q) P v = φ P • pointDifference h s P v :=
    connection_isometry_smul hB hP hφ hφ0 hh0 hh hiso hs
  have e2 : ∀ v, d01 (fun Q => φ Q • s Q) P v = φ P • d01 s P v := fun v => (dholo_dbar_smul_holomorphic hφ hs v).2
  simp only [superconn, nablaE, dbarV, dbarAdj, e1, e2, connForm_smul, wedge_smul, contr_smul,
    ← smul_add, Finset.smul_sum, smul_neg, smul_comm (φ P)]
  funext S
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Finset.mul_sum,
    mul_add, mul_neg, mul_left_comm]
end GlobalTheory.TorsionForm.Gauge
