-- Prove2me | Definitions.hex_cf.hex_51.Def_P05_ZeroFreeParallelogramModel
-- name    : P05_ZeroFreeParallelogramModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:02:01.719172+00:00
-- url     : https://prove2.me/theorems/cf5178c7-4115-5913-aee1-e37c2fdf6e81
-- title:
--   Boolean two-vector parallelograms
-- statement:
--   Two-coordinate Boolean vectors under componentwise XOR and the zero-free parallelogram condition.
-- source:
--   GitLab research/p13-prove2me-formalization, commit 73402ae966a954221d874d8ec833ae472f98c19a, .github/research/formalization/P13/A/workbench/P05-zero-free-parallelogram-20261208T150300Z/Proof.lean; fixed original event d786354462bbcb6c7862dd3f21252bd4be778f94.

import Std

namespace P13A.P05
abbrev Vec2 := Bool × Bool
def add (a b : Vec2) : Vec2 := (Bool.xor a.1 b.1, Bool.xor a.2 b.2)
def zero : Vec2 := (false, false)
def Statement : Prop :=
  ∀ (a b c : Vec2), a ≠ zero → b ≠ zero → c ≠ zero →
    add (add a b) c ≠ zero → a = b ∨ a = c ∨ b = c
end P13A.P05


