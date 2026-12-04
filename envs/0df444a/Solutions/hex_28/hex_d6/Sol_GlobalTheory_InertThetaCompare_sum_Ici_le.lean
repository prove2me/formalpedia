-- Prove2me | solution 1 for GlobalTheory.InertThetaCompare.sum_Ici_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:18:50.999213+00:00
-- url     : https://prove2.me/submissions/a6966efb-2f56-47fd-ac79-55d334b39647

import Mathlib
import Definitions.hex_25.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertPlaceSetting
import Definitions.hex_dd.hex_75.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_SphericalThetaInertPlaces
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.InertThetaCompare
namespace GlobalTheory.InertThetaCompare
theorem _root_.solution {n : ℕ} {μ : Fin n → ℤ} (hμ : Antitone μ) (k : Fin n) (S : Finset (Fin n))
    (hS : (Finset.Ici k).card = S.card) : ∑ i ∈ Finset.Ici k, μ i ≤ ∑ i ∈ S, μ i := by
  rw [← Finset.sum_inter_add_sum_sdiff (Finset.Ici k) S, ← Finset.sum_inter_add_sum_sdiff S (Finset.Ici k),
    Finset.inter_comm S]
  have h1 := Finset.sum_le_card_nsmul (Finset.Ici k \ S) μ (μ k) fun i hi =>
    hμ (Finset.mem_Ici.1 (Finset.mem_sdiff.1 hi).1)
  have h2 := Finset.card_nsmul_le_sum (S \ Finset.Ici k) μ (μ k) fun i hi =>
    hμ (le_of_not_ge fun h => (Finset.mem_sdiff.1 hi).2 (Finset.mem_Ici.2 h))
  rw [Finset.card_sdiff_comm hS] at h1
  linarith
end GlobalTheory.InertThetaCompare
