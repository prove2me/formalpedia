-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealTh.GForm.gform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:00:43.07296+00:00
-- url     : https://prove2.me/submissions/b3ab1785-6b1d-4cb4-9e3a-6ca7861524bc

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization
import Definitions.hex_38.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealThetaKernelFormula
import Theorems.hex_fd.hex_2f.Thm_GlobalTheory_CompanionTheory_RealTh_GForm_pol_mul
import Theorems.hex_3c.hex_ed.Thm_GlobalTheory_CompanionTheory_RealTh_GForm_pol_ofReal
import Theorems.hex_b2.hex_5f.Thm_GlobalTheory_CompanionTheory_RealTh_GForm_gform_zero
import Theorems.hex_e1.hex_21.Thm_GlobalTheory_CompanionTheory_RealTh_GForm_gform_ne_polar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealTh GlobalTheory.CompanionTheory.RealTh.GForm
namespace GlobalTheory.CompanionTheory.RealTh.GForm
theorem _root_.solution (n : ℤ) (a b c d r : ℝ) (hr : 0 < r) (hdet : a * d - b * c = 1) (z : ℂ) :
    rWR a b c d (fun y => PhiInf n (y * r)) z =
      (r : ℂ) ^ n.natAbs * ((d : ℂ) + Complex.I * ((c : ℂ) * (r : ℂ) ^ 2)) ^ (-((n.natAbs + 1 : ℕ) : ℤ)) *
        (if 0 ≤ n then (starRingEnd ℂ) z ^ n.natAbs else z ^ n.natAbs) *
        Complex.exp (2 * Real.pi * Complex.I * (((b : ℂ) + Complex.I * ((a : ℂ) * (r : ℂ) ^ 2)) /
          ((d : ℂ) + Complex.I * ((c : ℂ) * (r : ℂ) ^ 2))) * ((Complex.normSq z : ℝ) : ℂ)) := by
  change _ = _ * _ * pol n z * _
  by_cases hc : c = 0
  · exact gform_zero n a b c d r hc hdet z
  · have hz : z = ((‖z‖ : ℝ) : ℂ) * (Circle.exp (Complex.arg z) : ℂ) := by
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    have hs : ((Complex.normSq z : ℝ) : ℂ) = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    have hp : pol n z = ((‖z‖ : ℝ) : ℂ) ^ n.natAbs * pol n (Circle.exp (Complex.arg z) : ℂ) := by
      conv_lhs => rw [hz, pol_mul, pol_ofReal]
    rw [hs, hp]
    conv_lhs => rw [hz]
    exact gform_ne_polar n a b c d r ‖z‖ hr hc hdet _
end GlobalTheory.CompanionTheory.RealTh.GForm
