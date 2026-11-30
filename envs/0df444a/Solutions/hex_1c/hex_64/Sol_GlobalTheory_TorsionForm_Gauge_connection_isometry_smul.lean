-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.connection_isometry_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:34:42.788536+00:00
-- url     : https://prove2.me/submissions/d9d279d1-d502-45b6-aaec-b8579a052ec3

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_12.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometry
import Theorems.hex_71.hex_50.Thm_GlobalTheory_TorsionForm_Gauge_dholo_dbar_smul_holomorphic
import Theorems.hex_c2.hex_05.Thm_GlobalTheory_TorsionForm_Gauge_dholo_log_isometry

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
theorem _root_.solution {n : ℕ} {B : Set E} {h h' : Pt E g → ℝ} {φ : Pt E g → ℂ} {P : Pt E g}
    {s : Pt E g → Ext (n + n + g)}
    (hB : IsOpen B) (hP : P ∈ cov B g) (hφ : DifferentiableAt ℂ φ P)
    (hφ0 : ∀ Q ∈ cov B g, φ Q ≠ 0) (hh0 : ∀ Q ∈ cov B g, 0 < h Q) (hh : DifferentiableAt ℝ h P)
    (hiso : IsIsometry B h h' φ) (hs : DifferentiableAt ℝ s P) (v : Pt E g) :
    pointDifference h' (fun Q => φ Q • s Q) P v = φ P • pointDifference h s P v := by
  have e1 := (dholo_dbar_smul_holomorphic hφ hs v).1
  have e2 := dholo_log_isometry hB hP hφ hφ0 hh0 hh hiso v
  have hφP := hφ0 P hP
  funext S
  simp only [pointDifference, e1, e2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring
end GlobalTheory.TorsionForm.Gauge
