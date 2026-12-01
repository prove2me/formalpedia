-- Prove2me | solution 1 for NotCongruentOne.exists_minimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:04:26.712697+00:00
-- url     : https://prove2.me/submissions/216522de-d0e7-4d52-a6c0-bb92c6d1c307

import Mathlib
import Definitions.hex_67.hex_65.Def_BSDNotCongruentOne

set_option autoImplicit true
open NotCongruentOne
namespace NotCongruentOne
theorem _root_.solution {x y z : ℤ} (h : Sol x y z) : ∃ x0 y0 z0, Minimal x0 y0 z0 := by
  classical
  let S : Set ℕ := { n | ∃ s : ℤ × ℤ × ℤ, Sol s.1 s.2.1 s.2.2 ∧ n = s.1.natAbs }
  have hS : S.Nonempty := ⟨x.natAbs, ⟨x, y, z⟩, h, rfl⟩
  obtain ⟨s0, hs0, hs1⟩ := Nat.find_spec hS
  refine ⟨s0.1, s0.2.1, s0.2.2, hs0, fun x1 y1 z1 h1 => ?_⟩
  rw [← hs1]
  exact Nat.find_min' hS ⟨⟨x1, y1, z1⟩, h1, rfl⟩
end NotCongruentOne
