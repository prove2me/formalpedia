-- Prove2me | solution 1 for GlobalTheory.QLog.StepGen.ql_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:29:53.753456+00:00
-- url     : https://prove2.me/submissions/ff07bb48-60a0-4bb0-bd1e-4d55545eee3e

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_b7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricCocycleModIdealEqCoboundaryQuasiLogStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_2d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalGroupLawLogWithLinearPartStatement
import Definitions.hex_55.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDevissageGenerationStep
import Theorems.hex_86.hex_e2.Thm_GlobalTheory_QLog_StepGen_map_formalGroupLawCoboundaryOne_eq
import Theorems.hex_bb.hex_44.Thm_GlobalTheory_QLog_StepGen_cc_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_61.hex_e6.Thm_GlobalTheory_QLog_LogLin_map_formalGroupLawCoboundaryOne_eq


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
theorem _root_.solution (h : ∀ i, constantCoeff (μ i) = 0) {s : MvPowerSeries (Fin d) B}
    (hs : constantCoeff s = 0) : QL μ ⊤ (map (algebraMap B Q) s) := by
  refine ⟨cc_map _ hs, fun i => ⟨lin s i, trivial, coeff_map _ _ _⟩, fun α => ?_⟩
  refine ⟨coeff α (cob1 μ s), trivial, ?_⟩
  rw [← coeff_map, map_formalGroupLawCoboundaryOne_eq _ h]
  rfl
end GlobalTheory.QLog.StepGen
