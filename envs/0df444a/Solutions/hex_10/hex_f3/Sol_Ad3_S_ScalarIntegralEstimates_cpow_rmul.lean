-- Prove2me | solution 1 for Ad3.S.ScalarIntegralEstimates.cpow_rmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:13.729369+00:00
-- url     : https://prove2.me/submissions/4ccf659e-f28f-46dd-98d8-f66464e97256

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_9a.hex_e9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_ScalarIntegralEstimates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology NumberField IsDedekindDomain
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real ArithmeticFunction.Moebius NumberTheorySymbols
open Ad3 Ad3.S
open Ad3.S.ScalarIntegralEstimates
namespace Ad3.S.ScalarIntegralEstimates
theorem _root_.solution (r : ℝ) (hr : 0 < r) (x : ℂ) (hx : x ≠ 0) (y : ℂ) :
    ((r : ℂ) * x) ^ y = (r : ℂ) ^ y * x ^ y := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr' hx), Complex.log_ofReal_mul hr hx,
    Complex.cpow_def_of_ne_zero hr', Complex.cpow_def_of_ne_zero hx, ← Complex.exp_add,
    ← Complex.ofReal_log hr.le]
  ring_nf
end Ad3.S.ScalarIntegralEstimates
