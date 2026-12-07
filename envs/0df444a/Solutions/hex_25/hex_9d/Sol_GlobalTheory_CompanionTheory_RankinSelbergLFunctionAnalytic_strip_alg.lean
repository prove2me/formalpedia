-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic.strip_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:13:39.175809+00:00
-- url     : https://prove2.me/submissions/91c9693a-fc65-48d2-a4c1-8132393fbcbe

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFirst
import Definitions.hex_cb.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLFunctionAnalytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic
namespace GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic
theorem _root_.solution {s A Bq C G G' T T' sg gm g3 gr Es Ep Ls Lp Λs Λp R Bf : ℂ}
    (e1 : (s - 1) ^ 2 * Es = Bq * (C * G * T) * Λs * Ls)
    (e2 : s ^ 2 * Ep = A * (C * G' * T') * Λp * Lp)
    (e3 : A * Es = Bq * Ep) (e6 : T' = sg * gm * g3 * T)
    (e4 : -s * Ls * R = (s - 1) * Bf * gm * Lp)
    (e5 : sg * G' * R = gr * G * Bf)
    (hA : A ≠ 0) (hB : Bq ≠ 0) (hC : C ≠ 0) (hG : G ≠ 0) (hs : s - 1 ≠ 0) (hBf : Bf ≠ 0) (hgm : gm ≠ 0) :
    Lp * T * (-s * Λs - (s - 1) * (gr * g3) * Λp) = 0 := by
  subst e6
  have h1 : s ^ 2 * (C * G * T) * Λs * Ls - (s - 1) ^ 2 * (C * G' * (sg * gm * g3 * T)) * Λp * Lp = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hA hB)
    linear_combination (-A * s ^ 2) * e1 + (Bq * (s - 1) ^ 2) * e2 + (s ^ 2 * (s - 1) ^ 2) * e3
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hC hG) hs) hBf) hgm)
  linear_combination R * h1 + (s * C * G * T * Λs) * e4 + ((s - 1) ^ 2 * C * gm * g3 * T * Λp * Lp) * e5
end GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic
