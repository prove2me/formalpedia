-- Prove2me | Definitions.hex_e6.hex_0f.Def_SscTapes
-- name    : SscTapes
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:21.322246+00:00
-- url     : https://prove2.me/theorems/e60fb55f-797c-5fa4-b0ce-6669a6bc13e1
-- title:
--   Bounded transition segments and the six-state nonzero test
-- statement:
--   A transition segment is a proof about the ordinary transition function recording its length and visited interval. The six-state Turing machine scans a binary word and writes a one-bit answer.

import Definitions.hex_cd.hex_b0.Def_SscMachines

namespace Ssc

/-- One genuine TM0 transition and its new absolute head position. -/
def advance {q : ℕ} (M : Machine q) (z : Cfg q × ℤ) : Option (Cfg q × ℤ) :=
  (Turing.TM0.step M z.1).map (fun next => (next, z.2 + displacement M z.1))

/-- A length-indexed segment of the actual transition relation whose head stays in [lo,hi]. -/
inductive Segment {q : ℕ} (M : Machine q) (lo hi : ℤ) :
    Cfg q × ℤ → ℕ → Cfg q × ℤ → Prop
  | stop (z) (bounds : lo ≤ z.2 ∧ z.2 ≤ hi) : Segment M lo hi z 0 z
  | cons {z y w t} (bounds : lo ≤ z.2 ∧ z.2 ≤ hi)
      (step : advance M z = some y) (tail : Segment M lo hi y t w) :
      Segment M lo hi z (t+1) w

/-- Boolean scanner for a separator-terminated word. States 0 and 1 record whether a one has
appeared. The last four states write a one-bit answer and halt with the head on that bit. -/
def zeroTest : Machine 5 := fun state sym =>
  if state.val < 2 then
    if sym = .sep then some (2, .write (if state = 1 then .one else .zero))
    else some (if sym = .one ∨ state = 1 then 1 else 0, .move .right)
  else if state = 2 then some (3, .move .right)
  else if state = 3 then some (4, .write .sep)
  else if state = 4 then some (5, .move .left)
  else none

end Ssc


