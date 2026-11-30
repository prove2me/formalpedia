-- Prove2me | solution 1 for GlobalTheory.SeqCx.OneTermEnd.exists_sum_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:40:52.548885+00:00
-- url     : https://prove2.me/submissions/897d79dd-1215-4543-85c8-579517031da2

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_d7.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsBdOfVbdEqOfOneTermCycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeqCx GlobalTheory.SeqCx.OneTermEnd
open GlobalTheory.SeqCx
open Classical
namespace GlobalTheory.SeqCx.OneTermEnd
theorem _root_.solution {V : Type} (F : Set (List V)) (p : ℕ) {ι : Type} (S : Finset ι)
    (f : ι → List V →₀ ℤ) (hS : ∀ i ∈ S, ∃ b ∈ chains F (p + 1), bd V b = f i) :
    ∃ b ∈ chains F (p + 1), bd V b = ∑ i ∈ S, f i := by
  choose! g hg1 hg2 using hS
  refine ⟨∑ i ∈ S, g i, Submodule.sum_mem _ (fun i hi => hg1 i hi), ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i hi => hg2 i hi)
end GlobalTheory.SeqCx.OneTermEnd
