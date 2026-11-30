-- Prove2me | solution 1 for analyticOnNhd_tsum_of_summable_norm_on_compacts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:19:11.614565+00:00
-- url     : https://prove2.me/submissions/7955c318-f445-4723-a3a3-3f87decc9e42

module
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Theorems.hex_45.hex_9c.Thm_DifferentiableOn_analyticOnNhd_pi


set_option autoImplicit true
@[expose] public section
public section
open Filter Set
open scoped Classical
variable {ι κ F : Type*} [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
theorem _root_.solution
    {U : Set (ι → ℂ)} {f : κ → (ι → ℂ) → F}
    (hU : IsOpen U) (hf : ∀ n, AnalyticOnNhd ℂ (f n) U)
    (hmajorant : ∀ K ⊆ U, IsCompact K → ∃ M : κ → ℝ,
      Summable M ∧ ∀ n x, x ∈ K → ‖f n x‖ ≤ M n) :
    AnalyticOnNhd ℂ (fun x ↦ ∑' n, f n x) U := by
  have hs : SummableLocallyUniformlyOn f U :=
    SummableLocallyUniformlyOn_of_locally_bounded hU hmajorant
  exact hs.hasSumLocallyUniformlyOn.analyticOnNhd_pi hf hU
