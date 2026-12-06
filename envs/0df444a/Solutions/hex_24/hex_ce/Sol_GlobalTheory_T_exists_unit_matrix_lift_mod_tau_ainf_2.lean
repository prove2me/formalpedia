-- Prove2me | solution 2 for GlobalTheory.T.exists_unit_matrix_lift_mod_tau_ainf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:22:30.757797+00:00
-- url     : https://prove2.me/submissions/2526b8e7-9872-4466-b127-83bd86a7eb29

import Mathlib
import Definitions.hex_2c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMatrixLiftModTauAinf
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdFrobXiSub
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_11.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMatrixLiftModTauAinfStatement
import Theorems.hex_48.hex_15.Thm_GlobalTheory_WinLift_exists_unit_lift_mod_tau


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
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ F : BFrame ε, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : Matrix ι ι F.B), IsUnit U → ∃ V : Matrix ι ι (Ainf p O), IsUnit V ∧ ∀ i j, F.τ ∣ U i j - F.a (V i j) := by
  first | exact @GlobalTheory.WinLift.exists_unit_lift_mod_tau | exact GlobalTheory.WinLift.exists_unit_lift_mod_tau | (intros; apply GlobalTheory.WinLift.exists_unit_lift_mod_tau <;> assumption)
end _root_.GlobalTheory.T
