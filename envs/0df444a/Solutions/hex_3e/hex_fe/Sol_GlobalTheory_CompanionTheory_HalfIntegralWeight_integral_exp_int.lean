-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntegralWeight.integral_exp_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:21.938227+00:00
-- url     : https://prove2.me/submissions/c7b8dc07-5201-4cb2-92dc-966bd8aeed99

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_07.hex_f0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailBis
import Definitions.hex_1a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingOfBound
import Theorems.hex_43.hex_fb.Thm_UpperTheory_Reformulated_B_Yra2_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open MeasureTheory Complex Filter Topology
open scoped ComplexConjugate Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntegralWeight
namespace GlobalTheory.CompanionTheory.HalfIntegralWeight
theorem _root_.solution (j : ℤ) :
    ∫ x : ℝ in (0 : ℝ)..1, cexp (2 * π * I * j * x) = if j = 0 then 1 else 0 :=
  _root_.UpperTheory.Reformulated.B.Yra2.main j
end GlobalTheory.CompanionTheory.HalfIntegralWeight
