-- Prove2me | solution 1 for GlobalTheory.LvT.KerLat.word_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:13:49.641373+00:00
-- url     : https://prove2.me/submissions/1ca0e781-1b10-48f2-9b67-2705204efbc2

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_6d.hex_13.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_NablaLTwist
import Definitions.hex_a6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeErase
import Theorems.hex_52.hex_5a.Thm_GlobalTheory_LvT_KerLat_rowDiv_shift
import Theorems.hex_92.hex_1b.Thm_GlobalTheory_LvT_KerLat_weight_rowZ
import Theorems.hex_3b.hex_1b.Thm_Formalism_GradedWeylDivisibility_hwRowWeight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.KerLat
open MvPolynomial Formalism.GradedWeylDivisibility
namespace GlobalTheory.LvT.KerLat
theorem _root_.solution (R : Type) [CommRing R] {n : ℕ} (ν : Fin n → ℕ) (hν : Antitone ν)
    (w : List (Fin n × Fin n × ℕ)) :
    ∃ H, IsWeightedHomogeneous (rowZ n n) (applyWord R w (hw R le_rfl ν)) H := by
  induction w with
  | nil =>
    refine ⟨fun a => (rowNu (r := n) ν a : ℤ), fun d hd => ?_⟩
    have := hwRowWeight R n n le_rfl ν hν hd
    funext a
    rw [weight_rowZ, this]
  | cons x w ih =>
    obtain ⟨H, hH⟩ := ih
    exact ⟨_, rowDiv_shift R H _ _ _ _ hH⟩
end GlobalTheory.LvT.KerLat
