-- Prove2me | solution 1 for logHolo_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:09.650288+00:00
-- url     : https://prove2.me/submissions/4b671f99-3296-405a-9f1c-cbdd18eed5fb

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_e6.hex_1b.Thm_logHolo_analytic
public import Theorems.hex_a9.hex_18.Thm_logHolo_eventuallyEq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {G : ℂ → ℝ} {a : ℂ → ℂ} {A r : ℝ} {c : ℂ}
theorem _root_.solution (hG : Integrable G) (ha : Measurable a) (hA : ∀ η, ‖a η‖ ≤ A)
    (hrA : r * A < 1) {w : ℂ} (hw : w ∈ ball c r) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (logHolo G a c) w := by
  have h1 : ContDiffAt ℂ n (logHoloC G a c) w := (logHolo_analytic hG ha hA hrA hw).contDiffAt
  have h2 : ContDiffAt ℝ n (fun x => (logHoloC G a c x).re) w :=
    Complex.reCLM.contDiff.contDiffAt.comp w (h1.restrict_scalars ℝ)
  exact h2.congr_of_eventuallyEq (logHolo_eventuallyEq hG ha hA hrA hw)
