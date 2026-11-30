-- Prove2me | solution 1 for LogSobolev.deriv_gMinus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:59:23.305645+00:00
-- url     : https://prove2.me/submissions/f73691b9-8248-4e12-a852-6c3d8e5e8b33

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.phi_zero

set_option autoImplicit false
open Real Set Filter
open scoped BigOperators Topology
noncomputable section
open LogSobolev
namespace LogSobolev
theorem _root_.solution {t : ℝ} (ht : t < 1) : deriv gMinus t = -log (1 - t) - 1 := by
  unfold gMinus
  have h : 0 < 1 - t := by linarith
  have h1 : DifferentiableAt ℝ (fun s => 1 - s) t := differentiableAt_id.const_sub 1
  have h2 : DifferentiableAt ℝ (fun s => log (1 - s)) t :=
    (differentiableAt_log h.ne').comp t h1
  -- Apply deriv_mul with explicit equality
  have h_deriv : deriv (fun t => (1 - t) * log (1 - t)) t =
      deriv (fun s => 1 - s) t * log (1 - t) + (1 - t) * deriv (fun s => log (1 - s)) t :=
    deriv_mul h1 h2
  rw [h_deriv]
  -- Derivative of (1 - s) is -1
  have d1 : deriv (fun s => 1 - s) t = -1 := by
    have hd : HasDerivAt (fun s => 1 - s) (-1) t := by
      simpa [id] using (hasDerivAt_id t).const_sub (1 : ℝ)
    exact hd.deriv
  -- Derivative of log(1 - s) using chain rule
  have d2 : deriv (fun s => log (1 - s)) t = -1 / (1 - t) := by
    rw [deriv.log h1 h.ne', d1]
  rw [d1, d2]
  field_simp
  ring
end LogSobolev
