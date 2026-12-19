-- Prove2me | Definitions.hex_6d.hex_90.Def_CVQKD_TraceClass_Support
-- name    : CVQKD_TraceClass_Support
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:33.847+00:00
-- url     : https://prove2.me/theorems/6d901087-78b3-5c14-b5eb-06fad01f6129
-- title:
--   CVQKD definitions for TraceClass / Support
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.Support` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `extension_support`, `positive_sandwich_zero_left`, `positive_sandwich_zero_right` (3 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.Support` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/Support.lean#L12-L69

import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_3e.hex_4c.Def_CVQKD_TraceClass_LocalAction
import Definitions.hex_48.hex_50.Def_CVQKD_TraceClass_MarginalPositive
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
import Definitions.hex_fa.hex_85.Def_CVQKD_TraceClass_PositiveBasis
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap Matrix
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Positivity kills all cross terms when a positive sandwich vanishes. -/
theorem positive_sandwich_zero_right {T : H →L[ℂ] H} (hT : T.IsPositive) (A : H →L[ℂ] G)
    (hz : sandwich A T = 0) : T ∘L A.adjoint = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  have hdiag := sandwich_diagonal A hT x
  rw [hz, _root_.zero_apply, inner_zero_right, Complex.zero_re, adjoint_comp,
    positive_sqrt_adjoint hT, ContinuousLinearMap.comp_apply] at hdiag
  have hs : CFC.sqrt T (A.adjoint x) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiag.symm)
  have hsq := CFC.sqrt_mul_sqrt_self T ((ContinuousLinearMap.nonneg_iff_isPositive T).mpr hT)
  change T (A.adjoint x) = 0
  calc
    _ = CFC.sqrt T (CFC.sqrt T (A.adjoint x)) :=
      (congrArg (fun L : H →L[ℂ] H => L (A.adjoint x)) hsq).symm
    _ = 0 := by rw [hs, map_zero]

theorem positive_sandwich_zero_left {T : H →L[ℂ] H} (hT : T.IsPositive) (A : H →L[ℂ] G)
    (hz : sandwich A T = 0) : A ∘L T = 0 := by
  have h := congrArg (fun L : G →L[ℂ] H => L.adjoint) (positive_sandwich_zero_right hT A hz)
  simpa only [adjoint_comp, adjoint_adjoint, hT.isSymmetric.clm_adjoint_eq, map_zero] using h

variable {I F : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A positive mixed extension has the support of its marginal on the finite
register. This applies to infinite-rank extensions on unrestricted F. -/
theorem extension_support (T : TC (Blocks I F)) (hT : T.val.IsPositive)
    (P : Matrix I I ℂ) (hP : P.IsHermitian) (hPr : P * marginal T = marginal T) :
    localCross P P T = T := by
  let Q := 1 - P
  have hQr : Q * marginal T = 0 := by simp [Q, sub_mul, hPr]
  have hm : marginal (localCross Q Q T) = 0 := by rw [marginal_localCross, hQr, zero_mul]
  have htr : trace (localCross Q Q T) = 0 := by
    rw [← marginal_trace, hm, Matrix.trace_zero]
  have hz : (localCross Q Q T).val = 0 :=
    (trace_zero_positive_iff _ (localCross_positive Q T hT)).mp htr
  have hz' : sandwich (liftMatrix Q (F := F)) T.val = 0 := hz
  have hr := positive_sandwich_zero_right hT (liftMatrix Q (F := F)) hz'
  have hl := positive_sandwich_zero_left hT (liftMatrix Q (F := F)) hz'
  have hQP : liftMatrix Q (F := F) + liftMatrix P = 1 := by
    rw [← liftMatrix_add]
    simp [Q]
  have hQadj : (liftMatrix Q (F := F)).adjoint = liftMatrix Q := by
    rw [liftMatrix_adjoint]
    congr 1
    simp [Q, hP.eq]
  rw [hQadj] at hr
  have hrP : T.val ∘L liftMatrix P = T.val := by
    have h := congrArg (fun A : Blocks I F →L[ℂ] Blocks I F => T.val ∘L A) hQP
    simp only [comp_add, hr, zero_add] at h
    exact h.trans (by ext v; rfl)
  have hlP : liftMatrix P ∘L T.val = T.val := by
    have h := congrArg (fun A : Blocks I F →L[ℂ] Blocks I F => A ∘L T.val) hQP
    simp only [add_comp, hl, zero_add] at h
    exact h.trans (by ext v; rfl)
  apply Subtype.ext
  change liftMatrix P ∘L T.val ∘L (liftMatrix P).adjoint = T.val
  rw [liftMatrix_adjoint, hP.eq, ← comp_assoc, hlP, hrP]

end CVQKD.TraceClass


