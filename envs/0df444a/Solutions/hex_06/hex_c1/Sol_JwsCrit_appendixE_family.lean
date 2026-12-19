-- Prove2me | solution 1 for JwsCrit.appendixE_family
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:41:01.078311+00:00
-- url     : https://prove2.me/submissions/094f1f27-47a9-407d-bccb-724d28e5af04

import Mathlib
import Definitions.hex_a8.hex_ec.Def_JwsCrit

namespace JwsCrit

theorem aux_main_appendixE_family (n : String) (hn : n ∉ registered) (sup : List String) (hs : n ∉ sup) :
    wellFormed ⟨["alg", "crit", n], [n]⟩ ∧ ¬ processable sup ⟨["alg", "crit", n], [n]⟩ := by
  have h1 : n ≠ "alg" := fun e => hn (by simp [registered, e])
  have h2 : n ≠ "crit" := fun e => hn (by simp [registered, e])
  refine ⟨?_, ?_⟩
  · unfold wellFormed
    refine ⟨by simp [List.nodup_cons, Ne.symm h1, Ne.symm h2], fun _ => ⟨by simp, by simp, ?_⟩⟩
    intro m hm
    simp at hm
    subst hm
    simp [hn]
  · unfold processable
    intro hp
    exact hs (hp (by simp) n (by simp))

end JwsCrit

open JwsCrit

theorem solution (n : String) (hn : n ∉ registered) (sup : List String) (hs : n ∉ sup) :
    wellFormed ⟨["alg", "crit", n], [n]⟩ ∧ ¬ processable sup ⟨["alg", "crit", n], [n]⟩ :=
  JwsCrit.aux_main_appendixE_family n hn sup hs
