-- Prove2me | solution 1 for PalomarSnapshot.cauchy_derivatives
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:16:18.641551+00:00
-- url     : https://prove2.me/submissions/b8f95c41-80fc-4526-989d-7a976dcab957

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
import Theorems.hex_da.hex_ff.Thm_DiffContOnCl_iteratedDeriv_eq_circleIntegral_sub_zpow_mul


set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]
namespace PalomarSnapshot
theorem _root_.solution {c : ℂ} {r : ℝ} {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (Metric.ball c r))
    (hr : 0 < r) (n : ℕ) {w : ℂ} (hw : w ∈ Metric.ball c r) :
    iteratedDeriv n f w = (n.factorial : ℂ) * (2 * (Real.pi : ℂ) * I)⁻¹ *
      ∮ s in C(c, r), (s - w) ^ (-(n + 1 : ℤ)) * f s := by
  exact hf.iteratedDeriv_eq_circleIntegral_sub_zpow_mul hr n hw
end PalomarSnapshot
