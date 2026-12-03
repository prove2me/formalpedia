-- Prove2me | solution 1 for GlobalTheory.SW.SpanMain.summable_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:02:55.510854+00:00
-- url     : https://prove2.me/submissions/f35ba081-0293-46ce-a3fc-e280c3f45186

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Group

set_option autoImplicit false

theorem solution {α : Type} (𝓛 : Set α) (L : α) (u : α → ℝ)
    (h : Summable fun L' : {L' // L' ∈ 𝓛 ∧ L' ≠ L} => u L'.1) :
    Summable fun L' : 𝓛 => u L'.1 := by
  let s : Set 𝓛 := {x | (x : α) = L}
  have hs : s.Finite := Set.Subsingleton.finite (by
    intro x hx y hy
    exact Subtype.ext (hx.trans hy.symm))
  let e : ↑sᶜ ≃ {x // x ∈ 𝓛 ∧ x ≠ L} :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply hs.summable_compl_iff.mp
  exact e.summable_iff.mpr h
