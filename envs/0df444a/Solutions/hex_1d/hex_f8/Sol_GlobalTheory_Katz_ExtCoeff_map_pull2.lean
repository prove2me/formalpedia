-- Prove2me | solution 1 for GlobalTheory.Katz.ExtCoeff.map_pull2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:19:50.930788+00:00
-- url     : https://prove2.me/submissions/4a718484-4ec0-4c5f-9c8e-d721e3ba14ba

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_f5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundaryTwoCoboundaryOne
import Definitions.hex_bf.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UpPull2Cob1
import Theorems.hex_cd.hex_cf.Thm_GlobalTheory_Katz_ExtCoeff_map_inL
import Theorems.hex_8f.hex_a0.Thm_GlobalTheory_Katz_ExtCoeff_map_inR
import Theorems.hex_08.hex_67.Thm_GlobalTheory_Katz_ExtCoeff_inL_const
import Theorems.hex_a6.hex_2b.Thm_GlobalTheory_Katz_ExtCoeff_inR_const
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_72.hex_ab.Thm_GlobalTheory_Katz_CobCob_elim_has


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory
open GlobalTheory.Katz
open GlobalTheory.Katz.ExtCoeff
variable {O E : Type} [CommRing O] [CommRing E] {d : ℕ}
namespace GlobalTheory.Katz.ExtCoeff
theorem _root_.solution (h : O →+* E) (φ : Fin d → MvPowerSeries (Fin d) O)
    (t : MvPowerSeries (Fin d ⊕ Fin d) O) (hφ : ∀ i, constantCoeff (φ i) = 0) :
    pull2 (fun i => map h (φ i)) (map h t) = map h (pull2 φ t) := by
  unfold pull2 at2
  rw [map_subst (CobCob.elim_has (fun i => inL_const (hφ i)) (fun i => inR_const (hφ i)))]
  congr 1
  funext j
  cases j with
  | inl i => exact (map_inL h (φ i)).symm
  | inr i => exact (map_inR h (φ i)).symm
end GlobalTheory.Katz.ExtCoeff
