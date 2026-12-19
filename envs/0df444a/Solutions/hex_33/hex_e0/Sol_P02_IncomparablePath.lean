-- Prove2me | solution 1 for P02_IncomparablePath
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:32:24.505615+00:00
-- url     : https://prove2.me/submissions/a289da85-53a3-48e5-8e47-b48ab573bac1

import Definitions.hex_a6.hex_d5.Def_P02_IncomparablePathModel

namespace P02Blocks

variable {Q : Type}

theorem noFlip (R : Q → Q → Prop) (trans : ∀ x y z, R x y → R y z → R x z)
    (x z v : Q) (hinc : incomparable R x z)
    (cx : R x v ∨ R v x) (cz : R z v ∨ R v z) :
    R x v ↔ R z v := by
  constructor
  · intro h
    rcases cz with h' | h'
    · exact h'
    · exact (hinc.1 (trans x v z h h')).elim
  · intro h
    rcases cx with h' | h'
    · exact h'
    · exact (hinc.2 (trans z v x h h')).elim

theorem pathOrientation (R : Q → Q → Prop)
    (trans : ∀ x y z, R x y → R y z → R x z)
    (C : Q → Prop) (v : Q)
    (cmp : ∀ x, C x → R x v ∨ R v x)
    {x y : Q} (p : IncPath R C x y) :
    R x v ↔ R y v := by
  have both : C y ∧ (R x v ↔ R y v) := by
    induction p with
    | refl hx => exact ⟨hx, Iff.rfl⟩
    | @step b c path hc edge ih =>
      exact ⟨hc, ih.2.trans (noFlip R trans b c v edge (cmp b ih.1) (cmp c hc))⟩
  exact both.2

end P02Blocks

theorem solution : P02Blocks.Statement := by
  intro Q R trans
  exact ⟨P02Blocks.noFlip R trans, P02Blocks.pathOrientation R trans⟩
