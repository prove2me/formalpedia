-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_inertFrob_snd_483ed38ccdf9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:42:30.314042+00:00
-- url     : https://prove2.me/submissions/1897c555-7680-4484-ae55-a3aebe696fb9

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_59.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PKaPInert

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution {d : IndexData} {φ : Equiv.Perm (Emb d)} (hφ : IsFrobLike d φ)
    (hi : IsInertFrob d φ) (e : Emb d) : (φ e).2 = !e.2 := by
  obtain ⟨σ, b⟩ := e
  cases b with
  | false => simpa using hi σ
  | true =>
    have h := hφ.1 (σ, false)
    have hc : conjEmb d (σ, false) = (σ, true) := rfl
    rw [hc] at h
    rw [h]
    simp [conjEmb, hi σ]
end GroundTheory.Heights₂.Heights.TheoremB
