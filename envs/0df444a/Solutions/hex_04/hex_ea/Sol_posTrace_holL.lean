-- Prove2me | solution 1 for posTrace_holL
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:27:28.880613+00:00
-- url     : https://prove2.me/submissions/40935b8c-09d1-4975-b451-2d78bed7d4cd

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_99.hex_b6.Thm_posTrace_holA
public import Theorems.hex_d9.hex_ff.Thm_holL_eq
public import Theorems.hex_5e.hex_a0.Thm_holM_mem_unitary
public import Theorems.hex_51.hex_46.Thm_posTrace_conj
public import Theorems.hex_e6.hex_27.Thm_posTrace_smul


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    posTrace (holL G k r) =
      ENNReal.ofReal (k ^ 2 / 2) * ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), jac G r θ) := by
  rw [holL_eq, posTrace_smul _ (by positivity), posTrace_conj (holM_mem_unitary k hG hr),
    posTrace_holA k hG hr]
