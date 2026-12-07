-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic.one_sub_two_cpow_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:12:20.706782+00:00
-- url     : https://prove2.me/submissions/10ca8f10-5eaf-4ac5-86cc-0bc741c5cf56

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFirst
import Definitions.hex_cb.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLFunctionAnalytic
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
theorem _root_.solution {s : ℂ} (h : 0 < s.re) : 1 - (2 : ℂ) ^ s ≠ 0 := by
  intro h0
  have h1 : (2 : ℂ) ^ s = 1 := (sub_eq_zero.1 h0).symm
  have h2 : ‖((2 : ℝ) : ℂ) ^ s‖ = (2 : ℝ) ^ s.re := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num) s
  have h3 : (1 : ℝ) < (2 : ℝ) ^ s.re := Real.one_lt_rpow (by norm_num) h
  rw [show ((2 : ℝ) : ℂ) = 2 by norm_num, h1, norm_one] at h2
  linarith
end GlobalTheory.CompanionTheory.RankinSelbergLFunctionAnalytic
