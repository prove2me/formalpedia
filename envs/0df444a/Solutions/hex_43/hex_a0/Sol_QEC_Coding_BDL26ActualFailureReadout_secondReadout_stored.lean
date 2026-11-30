-- Prove2me | solution 1 for QEC.Coding.BDL26ActualFailureReadout.secondReadout_stored
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:48:38.898607+00:00
-- url     : https://prove2.me/submissions/dcd3a3b8-7bcc-44e7-a8bd-556fb3fc1b99

import Definitions.hex_48.hex_8a.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectProtection
import Definitions.hex_83.hex_d5.Def_QEC_Coding_FiniteAlternatingConstruction_HistoryLogicalResidual
import Definitions.hex_99.hex_ef.Def_QEC_Coding_FiniteAlternatingConstruction_LocalizedHistoryErrorDescent
import Definitions.hex_87.hex_b5.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoLocalBranchEndpoint
import Definitions.hex_c7.hex_b1.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoOldXStarEndpoint
import Definitions.hex_41.hex_68.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_ActualFailureReadout
import Theorems.hex_e4.hex_76.Thm_QEC_Coding_BDL26ActualFailureReadout_input_translate
import Theorems.hex_7a.hex_ca.Thm_QEC_Coding_BDL26RZPhysicalXStarTransport_original_input_eq


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26ActualFailureReadout
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26IndexedDecoder BDL26OwnerIncidenceMasks BDL26HistorySyndromeSensitivity
open BDL26HistoryErrorTelescoping BDL26HistoryLogicalResidual
open BDL26RZMap1CoordinateBridge BDL26RXLocalReplacement BDL26RZLocalReplacement
open BDL26LevelTwoCode BDL26LevelTwoDistance BDL26TannerLocalRegularity
open BDL26TransposedStoppedDecoder MultiscaleDecoder PauliSymplectic
open BDL26CSSHamiltonian
open scoped Classical BigOperators
namespace QEC.Coding.BDL26ActualFailureReadout
theorem _root_.solution (S : OddScale) (n : Nat) (u : XSyndromeDomain S n)
    (q : Physical S (n+2)) :
    secondReadout S n u q=(BDL26CanonicalHistoryMarks.inputAt S n
      (input S n (translateX S n u (flip S n q))) 0).val := by
  rw [BDL26RZPhysicalXStarTransport.original_input_eq,← input_translate]
  rfl
end QEC.Coding.BDL26ActualFailureReadout
