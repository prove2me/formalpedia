-- Prove2me | solution 1 for LogSobolev.differentiableAt_gPlus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:58:20.458852+00:00
-- url     : https://prove2.me/submissions/c69f0a02-6390-4641-be40-9aa038dd2931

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

set_option autoImplicit false
open Real Set Filter
open scoped BigOperators Topology
noncomputable section
open LogSobolev
namespace LogSobolev
theorem _root_.solution {t : ℝ} (ht : -1 < t) : DifferentiableAt ℝ gPlus t := by
  unfold gPlus
  have h : 0 < 1 + t := by linarith
  have h1 : DifferentiableAt ℝ (fun s => 1 + s) t := differentiableAt_id.const_add 1
  have h2 : DifferentiableAt ℝ (fun s => log (1 + s)) t :=
    (differentiableAt_log h.ne').comp t h1
  exact h1.mul h2
end LogSobolev
