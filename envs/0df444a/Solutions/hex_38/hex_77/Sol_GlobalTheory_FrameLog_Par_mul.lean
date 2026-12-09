-- Prove2me | solution 1 for GlobalTheory.FrameLog.Par.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T00:01:36.03881+00:00
-- url     : https://prove2.me/submissions/65c205dd-a72a-4287-ac3c-c61300e4d6bd

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_bf.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPf
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantLogarithm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_68.hex_d2.Thm_GlobalTheory_IntegralCombination_sum_eq_zero
import Theorems.hex_fd.hex_68.Thm_GlobalTheory_UU_TwistNonvan_sum_eq_zero
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul mat hermC sgn)
open ReciprocityTheory.ChartRestriction.G
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FrameLog
variable {N : ℕ}
namespace GlobalTheory.FrameLog
namespace Par
theorem _root_.solution {p : ℕ} {g h : Matrix (Fin N) (Fin N) ℂ} (hg : Par p g) (hh : Par p h) : Par p (g * h) := by
  refine ⟨by rw [det_mul]; exact mul_ne_zero hg.1 hh.1, fun a c hc ha => ?_⟩
  rw [mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℕ) < p
  · rw [hg.2 a k hk ha, zero_mul]
  · rw [hh.2 k c hc hk, mul_zero]
end Par
end GlobalTheory.FrameLog
