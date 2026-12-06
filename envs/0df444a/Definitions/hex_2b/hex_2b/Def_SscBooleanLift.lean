-- Prove2me | Definitions.hex_2b.hex_2b.Def_SscBooleanLift
-- name    : SscBooleanLift
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:06.076263+00:00
-- url     : https://prove2.me/theorems/2b2b6c8a-dad7-5e0e-aca8-9ed3e375011c
-- title:
--   Boolean circuits as polynomial-valued tensors at truncation length one
-- statement:
--   The Boolean network keeps its ordered ports and encodes each vertex circuit or equality test in the description. Its lifted entry is the constant polynomial zero or one.

import Definitions.hex_b7.hex_c1.Def_SscContraction

namespace Ssc.D1

def booleanLift {l r e : ℕ} (s prec : ℕ) (G : Ssc.Network l r e) : Input where
  s := s
  prec := prec
  ell := 1
  left := l
  right := r
  edges := e
  leftPort := Ssc.leftEdges G
  rightPort := Ssc.rightEdges G
  leftDescription v := (G.left v).encode.flatMap Ssc.symbolBits
  rightDescription v := (G.right v).encode.flatMap Ssc.symbolBits

noncomputable def booleanEntry {l r e : ℕ} (s prec : ℕ) (G : Ssc.Network l r e) :
    Entry (booleanLift s prec G) :=
  fun v args => if (Sum.elim G.left G.right v).eval args then 1 else 0

end Ssc.D1


