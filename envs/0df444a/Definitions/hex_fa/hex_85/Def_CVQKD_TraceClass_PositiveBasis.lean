-- Prove2me | Definitions.hex_fa.hex_85.Def_CVQKD_TraceClass_PositiveBasis
-- name    : CVQKD_TraceClass_PositiveBasis
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:04:45.12325+00:00
-- url     : https://prove2.me/theorems/fa859090-aa9d-5865-9efa-fd118780a431
-- title:
--   CVQKD definitions for TraceClass / PositiveBasis
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.PositiveBasis` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Extended positive trace and arbitrary Hilbert bases. No compact-operator eigenbasis, finite rank, or finiteness of the trace is assumed in this module. Specifically, it provides `finite_frame_adjoint_energy_le`, `positiveOperatorTrace_eq_basis`, `positive_sqrt_adjoint`, `positive_sqrt_diagonal` (4 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.PositiveBasis` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/PositiveBasis.lean#L15-L60

import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! Extended positive trace and arbitrary Hilbert bases. No compact-operator
eigenbasis, finite rank, or finiteness of the trace is assumed in this module. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate
namespace CVQKD.TraceClass
open CVQKD.Operator
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem positive_sqrt_adjoint {T : H →L[ℂ] H} (_hT : T.IsPositive) :
    (CFC.sqrt T).adjoint = CFC.sqrt T :=
  ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg T)).isSymmetric.clm_adjoint_eq

theorem positive_sqrt_diagonal {T : H →L[ℂ] H} (hT : T.IsPositive) (x : H) :
    (inner ℂ x (T x)).re = ‖CFC.sqrt T x‖ ^ 2 := by
  have hsq : CFC.sqrt T * CFC.sqrt T = T :=
    CFC.sqrt_mul_sqrt_self T ((ContinuousLinearMap.nonneg_iff_isPositive T).mpr hT)
  calc
    _ = (inner ℂ x (CFC.sqrt T (CFC.sqrt T x))).re := by
      congr 2
      exact (congrArg (fun L : H →L[ℂ] H => L x) hsq).symm
    _ = (inner ℂ (CFC.sqrt T x) (CFC.sqrt T x)).re := by
      rw [← ContinuousLinearMap.adjoint_inner_right, positive_sqrt_adjoint hT]
    _ = _ := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

/-- A finite orthonormal frame tests at most the full squared-column sum of
the adjoint operator. The right side may be infinite. -/
theorem finite_frame_adjoint_energy_le {ι : Type*} (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] G) {m : ℕ} (v : Fin m → G) (hv : Orthonormal ℂ v) :
    (∑ i, ENNReal.ofReal (‖A.adjoint (v i)‖ ^ 2)) ≤
      ∑' j, ENNReal.ofReal (‖A (b j)‖ ^ 2) := by
  calc
    _ = ∑ i, ∑' j, ENNReal.ofReal (‖inner ℂ (b j) (A.adjoint (v i))‖ ^ 2) := by
      simp only [hilbertBasis_tsum_norm_sq]
    _ = ∑' j, ∑ i, ENNReal.ofReal (‖inner ℂ (v i) (A (b j))‖ ^ 2) := by
      rw [← tsum_fintype (L := SummationFilter.unconditional _), ENNReal.tsum_comm]
      simp only [tsum_fintype, ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro j
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hv.sum_inner_products_le (s := Finset.univ) (A (b j)))

/-- Agreement with the established basis-free positive trace, including
infinite trace. This is the bridge used to avoid an unproved eigenbasis. -/
theorem positiveOperatorTrace_eq_basis {ι : Type*} (b : HilbertBasis ι ℂ H)
    {T : H →L[ℂ] H} (hT : T.IsPositive) :
    positiveOperatorTrace T = ∑' i, ENNReal.ofReal (inner ℂ (b i) (T (b i))).re := by
  apply le_antisymm
  · apply positiveOperatorTrace_le
    intro m v hv
    simp_rw [positive_sqrt_diagonal hT]
    have h := finite_frame_adjoint_energy_le b (CFC.sqrt T) v hv
    rwa [positive_sqrt_adjoint hT] at h
  · exact orthonormal_tsum_diagonal_le_trace T b b.orthonormal

end CVQKD.TraceClass


