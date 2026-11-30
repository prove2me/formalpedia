-- Prove2me | solution 1 for HasSumLocallyUniformlyOn.iteratedPartialDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:19:00.261054+00:00
-- url     : https://prove2.me/submissions/f13a7fb4-782f-4f56-9710-99482ae4344e

module
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Theorems.hex_3a.hex_22.Thm_SeveralComplexVariables_iteratedPartialDeriv_finset_sum


set_option autoImplicit true
@[expose] public section
public section
open Filter Set
open scoped Classical
variable {ι κ F : Type*} [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
namespace HasSumLocallyUniformlyOn
theorem _root_.solution
    {U : Set (ι → ℂ)} {f : κ → (ι → ℂ) → F} {g : (ι → ℂ) → F}
    (hsum : HasSumLocallyUniformlyOn f g U)
    (hf : ∀ n, AnalyticOnNhd ℂ (f n) U) (hU : IsOpen U) (is : List ι) :
    HasSumLocallyUniformlyOn (fun n => SeveralComplexVariables.iteratedPartialDeriv is (f n))
      (SeveralComplexVariables.iteratedPartialDeriv is g) U := by
  have h := TendstoLocallyUniformlyOn.iteratedPartialDeriv hsum
    (Eventually.of_forall fun t => Finset.analyticOnNhd_fun_sum t fun n _ => hf n) hU is
  exact h.congr_inseparable (Eventually.of_forall fun t z hz => Inseparable.of_eq
    (SeveralComplexVariables.iteratedPartialDeriv_finset_sum t (fun n _ => hf n) hU is hz))
end HasSumLocallyUniformlyOn
