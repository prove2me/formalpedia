-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_dominant_antitone_e9b7f30501cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:00:53.9222+00:00
-- url     : https://prove2.me/submissions/589ae3f2-1f9e-4711-87b5-7826b6babeaa

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_eb.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PCBounds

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
theorem _root_.solution (d : IndexData) (u : Weight d) (hu : IsDominant d u) (τ : Fin d.f) :
    ∀ i l : Fin d.N, i.val ≤ l.val → u (τ, l) ≤ u (τ, i) := by
  have key : ∀ k : ℕ, ∀ i l : Fin d.N, l.val = i.val + k → u (τ, l) ≤ u (τ, i) := by
    intro k
    induction k with
    | zero =>
      intro i l h
      have : l = i := Fin.ext (by omega)
      rw [this]
    | succ k ih =>
      intro i l h
      have hm : i.val + k < d.N := by have := l.isLt; omega
      let m : Fin d.N := ⟨i.val + k, hm⟩
      have h1 : u (τ, l) ≤ u (τ, m) := by
        have := hu τ m l (by simp [m]; omega)
        linarith
      have h2 : u (τ, m) ≤ u (τ, i) := ih i m rfl
      linarith
  intro i l h
  exact key (l.val - i.val) i l (by omega)
end GroundTheory.Heights₂.Heights.TheoremB
