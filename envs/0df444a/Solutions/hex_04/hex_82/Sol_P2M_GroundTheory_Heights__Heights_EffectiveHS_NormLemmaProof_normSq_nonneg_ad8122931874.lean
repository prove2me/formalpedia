-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_normSq_nonneg_ad8122931874
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:44:11.690288+00:00
-- url     : https://prove2.me/submissions/f1e6b919-43ac-4b15-a872-480110d63468

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNormLemmaX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Filter Topology Metric Set
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
namespace GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
theorem _root_.solution {n : ℕ} (v : Fin n → ℂ) : 0 ≤ normSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
end GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
