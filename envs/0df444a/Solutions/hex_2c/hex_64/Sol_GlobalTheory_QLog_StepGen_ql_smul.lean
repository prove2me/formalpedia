-- Prove2me | solution 1 for GlobalTheory.QLog.StepGen.ql_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:30:42.748814+00:00
-- url     : https://prove2.me/submissions/c4b804c4-3eac-4751-a53f-8172e046a46a

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_b7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleModIdealEqCoboundaryQuasiLogStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_2d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLogWithLinearPartStatement
import Definitions.hex_55.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDevissageGenerationStep
import Theorems.hex_0e.hex_30.Thm_GlobalTheory_QLog_StepGen_cc_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.StepGen
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {d : ℕ}
  {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B}
namespace GlobalTheory.QLog.StepGen
theorem _root_.solution (h : ∀ i, constantCoeff (μ i) = 0) (r : B) {f : MvPowerSeries (Fin d) Q}
    (hf : QL μ ⊤ f) : QL μ ⊤ (algebraMap B Q r • f) := by
  refine ⟨by rw [constantCoeff_smul, hf.1, smul_zero], fun i => ?_, fun α => ?_⟩
  · obtain ⟨a, -, ha⟩ := hf.2.1 i
    exact ⟨r * a, trivial, by rw [map_mul, ← ha]; exact coeff_smul _ _ _⟩
  · obtain ⟨a, -, ha⟩ := hf.2.2 α
    exact ⟨r * a, trivial, by rw [formalCoboundary_smul (cc_up h), coeff_smul, ha, map_mul]⟩
end GlobalTheory.QLog.StepGen
