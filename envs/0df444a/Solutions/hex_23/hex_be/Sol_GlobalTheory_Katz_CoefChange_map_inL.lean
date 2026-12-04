-- Prove2me | solution 1 for GlobalTheory.Katz.CoefChange.map_inL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:33:03.611485+00:00
-- url     : https://prove2.me/submissions/49938174-4f86-4ebe-bbb6-95e0d8daeb3d

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_3b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapCoboundarySwapPullbackCommute
import Theorems.hex_2b.hex_a8.Thm_P2M_GlobalTheory_Katz_CoefChange_map_subst__146c380697b2
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory
open GlobalTheory.Katz
open GlobalTheory.Katz.CoefChange
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ} {τ : Type}
namespace GlobalTheory.Katz.CoefChange
theorem _root_.solution (r : R →+* S) (f : MvPowerSeries (Fin d) R) : map r (inL f) = inL (map r f) := by
  unfold inL
  rw [map_subst' r _ (fun _ => constantCoeff_X _)]
  congr 1
  funext i
  exact map_X r _
end GlobalTheory.Katz.CoefChange
