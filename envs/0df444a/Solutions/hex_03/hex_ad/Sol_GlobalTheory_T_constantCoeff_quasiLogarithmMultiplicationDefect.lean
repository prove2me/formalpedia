-- Prove2me | solution 1 for GlobalTheory.T.constantCoeff_quasiLogarithmMultiplicationDefect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:26:37.619489+00:00
-- url     : https://prove2.me/submissions/16b043a9-352f-48cb-ac3b-3617161110fd

import Mathlib
import Definitions.hex_64.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffQuasiLogarithmMultiplicationDefect
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_94.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffQuasiLogarithmMultiplicationDefectStatement
import Theorems.hex_99.hex_02.Thm_GlobalTheory_QLogDefect_constantCoeff_defect


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B), IsLift θ μ → ∀ f : MvPowerSeries (Fin d) Q, QL μ ⊤ f → ∀ n : ℕ, constantCoeff (defect μ n f) = 0 := by
  first | exact @GlobalTheory.QLogDefect.constantCoeff_defect | exact GlobalTheory.QLogDefect.constantCoeff_defect | (intros; apply GlobalTheory.QLogDefect.constantCoeff_defect <;> assumption)
end _root_.GlobalTheory.T
