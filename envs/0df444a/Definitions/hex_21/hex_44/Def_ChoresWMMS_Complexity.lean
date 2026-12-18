-- Prove2me | Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity
-- name    : ChoresWMMS_Complexity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:14.903525+00:00
-- url     : https://prove2.me/theorems/21445338-5490-5580-a28d-d27d20192ba7
-- title:
--   Rational instances and their binary encoding
-- statement:
--   A rational instance has $n\ge 1$ agents, $m$ items, rational weights and rational costs; it describes a real instance. Its code is the self-delimiting binary code of $n$, $m$, the weights and the costs row by row (each rational as a sign bit, numerator and denominator); an allocation is coded by the index of each item's owner. Polynomial time refers to `CookPvsNP.PolyTimeComputable` (one-tape Turing machine) on these codes.
-- source:
--   Bo Li, Fangxiao Wang and Shiji Xing, Constant Weighted Maximin Share Approximations for Chores, arXiv:2510.06581v2, Theorem 2, p. 8; Appendix A.2, pp. 29-30

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

/-!
# Rational instances and their binary encoding (Theorem 2 and the `(24+ϵ)` result)

arXiv:2510.06581v2, Theorem 2 (p. 8), Section 4.1 (p. 9) and Appendix A.2 (pp. 29–30). The paper
fixes no computation model. Here: rational weights and costs, a canonical self-delimiting binary
encoding, and polynomial time in the length of that encoding on Cook's one-tape Turing machine
(`CookPvsNP.PolyTimeComputable`, a published platform definition).
-/

noncomputable section

namespace ChoresWMMS

/-- An instance with rational data: `nPred + 1 ≥ 1` agents (the paper's `N` is nonempty) and `m`
items, weights `w` and costs `v`. -/
structure RatInstance where
  nPred : ℕ
  m : ℕ
  w : Fin (nPred + 1) → ℚ
  v : Fin (nPred + 1) → Fin m → ℚ

namespace RatInstance

/-- The real instance described by a rational instance. -/
def toInstance (I : RatInstance) : Instance (Fin (I.nPred + 1)) (Fin I.m) :=
  ⟨fun i => (I.w i : ℝ), fun i e => (I.v i e : ℝ)⟩

/-- Self-delimiting binary code of a natural number (least significant bit first). -/
def encNat (a : ℕ) : List Bool :=
  (Nat.bits a).flatMap (fun b => [true, b]) ++ [false]

/-- Code of a rational number: sign bit, then numerator absolute value and denominator. -/
def encRat (q : ℚ) : List Bool :=
  decide (q.num < 0) :: encNat q.num.natAbs ++ encNat q.den

/-- Binary code of a rational instance: `n`, `m`, the weights, then the costs row by row. -/
def code (I : RatInstance) : List Bool :=
  encNat (I.nPred + 1) ++ encNat I.m ++
    (List.finRange (I.nPred + 1)).flatMap (fun i => encRat (I.w i)) ++
    (List.finRange (I.nPred + 1)).flatMap fun i =>
      (List.finRange I.m).flatMap fun e => encRat (I.v i e)

/-- Code of an allocation: the index of the owner of each item, in item order. -/
def allocationCode {n m : ℕ} (A : Fin m → Fin n) : List Bool :=
  (List.finRange m).flatMap fun e => encNat (A e).val

end RatInstance

end ChoresWMMS


