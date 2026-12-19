-- Prove2me | Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
-- name    : CVQKD_TraceClass_TraceNormApproximation
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:58.635421+00:00
-- url     : https://prove2.me/theorems/b09c4a59-eada-5d59-971d-af74e3598409
-- title:
--   CVQKD definitions for TraceClass / TraceNormApproximation
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.TraceNormApproximation` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Finite sums of square-root columns approximate every positive trace-class operator in the new trace norm. This uses the existing basis-independent positive trace and Bessel's inequality, with no compact spectral theorem. Specifically, it provides `columnApprox`, `columnApprox_diagonal`, `columnApprox_error`, `columnApprox_residual_positive`, `columnApprox_tendsto`, `columnApprox_trace`, `exists_columnApprox`, `positive_hasSum_sqrt_columns`, `rankOneHermitian`, `rankOneHermitian_norm`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.TraceNormApproximation` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/TraceNormApproximation.lean#L13-L102

import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_fa.hex_85.Def_CVQKD_TraceClass_PositiveBasis
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! Finite sums of square-root columns approximate every positive trace-class
operator in the new trace norm. This uses the existing basis-independent
positive trace and Bessel's inequality, with no compact spectral theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap InnerProductSpace Filter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def rankOneHermitian (x : H) : HermitianTC H :=
  ofPositive (rankOneTC x x) (isPositive_rankOne_self x)

@[simp] theorem rankOneHermitian_operator (x : H) : operator (rankOneHermitian x) = rankOne ℂ x x := rfl

theorem rankOneHermitian_positive (x : H) : Positive (rankOneHermitian x) := isPositive_rankOne_self x

@[simp] theorem rankOneHermitian_trace (x : H) : realTrace (rankOneHermitian x) = ‖x‖ ^ 2 := by
  change (trace (rankOneTC x x)).re = _
  rw [trace_rankOneTC]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

@[simp] theorem rankOneHermitian_norm (x : H) : ‖rankOneHermitian x‖ = ‖x‖ ^ 2 := by
  change traceNorm (rankOneHermitian x) = _
  rw [(rankOneHermitian_positive x).traceNorm_eq, rankOneHermitian_trace]

variable {ι : Type*}

def columnApprox (b : HilbertBasis ι ℂ H) (T : HermitianTC H) (s : Finset ι) : HermitianTC H :=
  ∑ i ∈ s, rankOneHermitian (CFC.sqrt (operator T) (b i))

theorem columnApprox_trace (b : HilbertBasis ι ℂ H) (T : HermitianTC H) (s : Finset ι) :
    realTrace (columnApprox b T s) = ∑ i ∈ s, ‖CFC.sqrt (operator T) (b i)‖ ^ 2 := by
  simp only [columnApprox, map_sum, rankOneHermitian_trace]

theorem columnApprox_diagonal (b : HilbertBasis ι ℂ H) {T : HermitianTC H} (hT : Positive T)
    (s : Finset ι) (x : H) :
    (inner ℂ x (operator (columnApprox b T s) x)).re =
      ∑ i ∈ s, ‖inner ℂ (b i) (CFC.sqrt (operator T) x)‖ ^ 2 := by
  simp only [columnApprox, map_sum, sum_apply, inner_sum, Complex.re_sum,
    rankOneHermitian_operator]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_right_rankOne_apply, ← inner_conj_symm x (CFC.sqrt (operator T) (b i)),
    mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  congr 2
  rw [← adjoint_inner_right, positive_sqrt_adjoint hT]

theorem columnApprox_residual_positive (b : HilbertBasis ι ℂ H)
    {T : HermitianTC H} (hT : Positive T) (s : Finset ι) : Positive (T - columnApprox b T s) := by
  apply isPositive_def'.mpr
  refine ⟨operator_adjoint _, ?_⟩
  intro x
  change 0 ≤ (inner ℂ (operator (T - columnApprox b T s) x) x).re
  have hre : (inner ℂ (operator (T - columnApprox b T s) x) x).re =
      (inner ℂ x (operator (T - columnApprox b T s) x)).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [hre, map_sub, sub_apply, inner_sub_right, Complex.sub_re,
    columnApprox_diagonal b hT, positive_sqrt_diagonal hT]
  exact sub_nonneg.mpr (b.orthonormal.sum_inner_products_le _)

theorem columnApprox_error (b : HilbertBasis ι ℂ H) {T : HermitianTC H} (hT : Positive T)
    (s : Finset ι) :
    ‖T - columnApprox b T s‖ = realTrace T - ∑ i ∈ s, ‖CFC.sqrt (operator T) (b i)‖ ^ 2 := by
  change traceNorm (T - columnApprox b T s) = _
  rw [(columnApprox_residual_positive b hT s).traceNorm_eq, map_sub, columnApprox_trace]

theorem positive_hasSum_sqrt_columns (b : HilbertBasis ι ℂ H)
    {T : HermitianTC H} (hT : Positive T) :
    HasSum (fun i => ‖CFC.sqrt (operator T) (b i)‖ ^ 2) (realTrace T) := by
  have hfin := (positive_mem_iff hT).mp (operator_mem T)
  have he := positiveOperatorTrace_eq_basis b hT
  simp_rw [positive_sqrt_diagonal hT] at he
  have hs := ENNReal.summable_toReal (he ▸ hfin)
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at hs
  convert hs.hasSum using 1
  rw [positive_trace _ hT, he,
    ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

theorem columnApprox_tendsto (b : HilbertBasis ι ℂ H) {T : HermitianTC H} (hT : Positive T) :
    Tendsto (columnApprox b T) atTop (nhds T) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (positive_hasSum_sqrt_columns b hT).const_sub (realTrace T)
  simpa only [sub_self, ← columnApprox_error b hT, norm_sub_rev,
    SummationFilter.unconditional] using h

theorem exists_columnApprox (b : HilbertBasis ι ℂ H) {T : HermitianTC H} (hT : Positive T)
    {ε : ℝ} (hε : 0 < ε) : ∃ s : Finset ι, ‖T - columnApprox b T s‖ < ε := by
  have h := (columnApprox_tendsto b hT).eventually (Metric.ball_mem_nhds T hε)
  obtain ⟨s, hs⟩ := h.exists
  exact ⟨s, by simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hs⟩

end CVQKD.TraceClass.HermitianTC


