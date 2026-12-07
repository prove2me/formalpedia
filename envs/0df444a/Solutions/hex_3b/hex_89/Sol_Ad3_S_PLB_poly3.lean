-- Prove2me | solution 1 for Ad3.S.PLB.poly3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:52.611949+00:00
-- url     : https://prove2.me/submissions/5cb627b8-3fd3-454d-9be8-d7ce7c0d1220

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_be.hex_0c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_SecondDifferenceCpowBound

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
open Ad3.S.PLB
namespace Ad3.S.PLB
theorem _root_.solution (s : ℂ) : ‖s - 1‖ * (‖s‖ * ‖s + 1‖) ≤ (1 + ‖s‖) ^ 3 := by
  have h1 : ‖s - 1‖ ≤ 1 + ‖s‖ := by have := norm_sub_le s 1; rw [norm_one] at this; linarith
  have h2 : ‖s + 1‖ ≤ 1 + ‖s‖ := by have := norm_add_le s 1; rw [norm_one] at this; linarith
  have h0 : 0 ≤ ‖s‖ := norm_nonneg _
  calc ‖s - 1‖ * (‖s‖ * ‖s + 1‖) ≤ (1 + ‖s‖) * ((1 + ‖s‖) * (1 + ‖s‖)) := by
        apply mul_le_mul h1 _ (by positivity) (by positivity)
        exact mul_le_mul (by linarith) h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring
end Ad3.S.PLB
