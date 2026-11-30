-- Prove2me | solution 1 for QEC.Coding.BDL26LocalSearchFailureReduction.successful_chiX_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T08:20:26.873388+00:00
-- url     : https://prove2.me/submissions/69428a4f-446b-40ff-b7b8-039398d56fa7

import Definitions.hex_d4.hex_8c.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_FirstZeroFaceEndpoint
import Definitions.hex_de.hex_ce.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LocalSearchFailureReduction
import Theorems.hex_6b.hex_e5.Thm_QEC_Coding_BDL26LocalSearchFailureReduction_fullPotential_spec
import Theorems.hex_8d.hex_2a.Thm_QEC_Coding_BDL26ActualFailureReadout_chiX_top_coefficient
import Theorems.hex_08.hex_9f.Thm_QEC_Coding_BDL26ActualFailureReadout_full_residual
import Theorems.hex_10.hex_25.Thm_QEC_Coding_BDL26HistoryLogicalResidual_top_zero_iff_boundary


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LocalSearchFailureReduction
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26IndexedDecoder BDL26OwnerIncidenceMasks BDL26HistorySyndromeSensitivity
open BDL26HistoryErrorTelescoping BDL26HistoryLogicalResidual
open BDL26RZMap1CoordinateBridge BDL26RXLocalReplacement BDL26RZLocalReplacement
open BDL26LevelTwoCode BDL26LevelTwoDistance BDL26TannerLocalRegularity
open BDL26TransposedStoppedDecoder MultiscaleDecoder PauliSymplectic
open BDL26CSSHamiltonian BDL26ActualFailureReadout
open scoped Classical BigOperators
namespace QEC.Coding.BDL26LocalSearchFailureReduction
theorem _root_.solution (S : OddScale) (n : Nat) (u : XSyndromeDomain S n)
    (q : Physical S (n+2)) (hs : firstReadout S n u=0)
    (hb : localSuccess S (secondReadout S n u q)) :
    BDL26LogicalDefectProtection.chiX S n u q=0 := by
  rw [chiX_top_coefficient]
  apply (top_zero_iff_boundary S n (input S n u) (flip S n q)).mpr
  refine ⟨fullPotential S n u q hs hb,?_⟩
  rw [full_residual]
  exact fullPotential_spec S n u q hs hb
end QEC.Coding.BDL26LocalSearchFailureReduction
