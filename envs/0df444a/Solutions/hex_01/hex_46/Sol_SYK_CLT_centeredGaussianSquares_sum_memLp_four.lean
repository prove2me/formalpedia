-- Prove2me | solution 1 for SYK.CLT.centeredGaussianSquares_sum_memLp_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:14:42.188825+00:00
-- url     : https://prove2.me/submissions/611ad30b-d28d-437d-b657-f29eda74ba94

module
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_fc.hex_c4.Def_SYK_CLT_Quadratic_GaussianFourthMoment
public import Theorems.hex_26.hex_22.Thm_SYK_CLT_centeredGaussianSquare_eval_memLp_four

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
theorem _root_.solution {ι : Type*} [Fintype ι] :
    MemLp (fun g : ι → ℝ => ∑ i : ι, centeredGaussianSquare (g i)) 4
      (gaussianCouplings ι) := by
  classical
  apply memLp_finsetSum Finset.univ
  intro i _
  exact centeredGaussianSquare_eval_memLp_four i
end SYK.CLT
