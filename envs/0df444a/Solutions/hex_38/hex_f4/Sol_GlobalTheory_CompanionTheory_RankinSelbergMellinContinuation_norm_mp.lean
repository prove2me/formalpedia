-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.norm_mp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T12:01:21.504607+00:00
-- url     : https://prove2.me/submissions/63f7d9e1-2320-4185-b24b-947331032cef

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergMeromorphicContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.GodementSectionLocal
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ENNReal ComplexConjugate
open Ad3
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem solution (a : Fˣ) (s : ℂ) : ‖mp a s‖ = (modulus (a : F) : ℝ) ^ s.re := by 
  have ha_ne : modulus (a : F) ≠ 0 := fun h0 => by
    have h1 : modulus (a : F) * modulus (a : F)⁻¹ = 1 := by
      rw [← modulus_mul, mul_inv_cancel₀ a.ne_zero, modulus_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have ha_pos : (0 : ℝ) < (modulus (a : F) : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha_ne)
  exact Complex.norm_cpow_eq_rpow_re_of_pos ha_pos s
