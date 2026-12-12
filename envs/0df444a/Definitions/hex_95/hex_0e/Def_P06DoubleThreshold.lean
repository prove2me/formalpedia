-- Prove2me | Definitions.hex_95.hex_0e.Def_P06DoubleThreshold
-- name    : P06DoubleThreshold
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T05:16:01.527981+00:00
-- url     : https://prove2.me/theorems/950e3875-ff5e-5666-a5c7-abc003db7a79
-- title:
--   Ordinary source degree for double thresholds and prefix-guarded block recodings
-- statement:
--   Take $n$ complementary pairs of variables and $z$ equality pairs. The two sides forbid every all-one subset of sizes $a,b$ respectively. In the raw system ($r=1$) there are just the actual pair and threshold clauses. For $r\ge2$ use one output per signed input word of length 2 through $r$. Each is defined by the first-false prefix clauses and one reverse clause. In an ordered threshold row replace its initial complete $r$-blocks by their outputs, retaining the final short suffix. Include weakenings by at most $r-1$ signed literals on pair clauses and, for rows shorter than $r$, all weakenings through width $r+1$. Every variable also has its own Boolean generator. `Exact` concerns the minimum degree of the source in variables and slots before substitution. Identities quantify over all commutative characteristic-two algebras. `optimum` scans a row of Pascal parities over the critical range.
-- source:
--   Double-threshold source-degree calculation and one-layer block recoding, 11 December 2026. The proof uses an explicit reversed-Pascal separation functional and ordinary ring telescoping.

import Std

namespace TwoTail.Gates
structure F2Ops (R : Type) where
  z : R
  u : R
  a : R → R → R
  m : R → R → R
  az : ∀ x, a z x = x
  aa : ∀ x y t, a (a x y) t = a x (a y t)
  ac : ∀ x y, a x y = a y x
  self : ∀ x, a x x = z
  mu : ∀ x, m u x = x
  mz : ∀ x, m z x = z
  ma : ∀ x y t, m (m x y) t = m x (m y t)
  mc : ∀ x y, m x y = m y x
  dist : ∀ x y t, m x (a y t) = a (m x y) (m x t)
end TwoTail.Gates

namespace TwoTail.Template
variable {α R : Type}
abbrev Source (α : Type) := List (List α)
def evMono (one : R) (mul : R → R → R) (e : α → R) (m : List α) : R :=
  (m.map e).foldr mul one
def evSource (zero one : R) (add mul : R → R → R) (e : α → R) (p : Source α) : R :=
  (p.map (evMono one mul e)).foldr add zero
end TwoTail.Template

namespace TwoTail
open Gates Template

/-- Pascal coefficients modulo two. `profile a k` at positive k is
    the parity of (k−1 choose a−1). The zero threshold is constant one. -/
def pascal : Nat → Nat → Bool
  | 0, j => j == 0
  | _+1, 0 => true
  | n+1, j+1 => xor (pascal n j) (pascal n (j+1))

def profile : Nat → Nat → Bool
  | 0, k => k == 0
  | _+1, 0 => false
  | a+1, k+1 => pascal k a

def high (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f (n+1) then n+1 else high f n

def optimum (a b : Nat) := high (profile a) (a+b-1)

/-- `n` complementary pairs, `z` equality pairs. The unextended formula
    uses `r=1`; for r≥2 each auxiliary names one signed input block. -/
structure Code where
  n : Nat
  z : Nat
  a : Nat
  b : Nat
  r : Nat

def width (c : Code) (s : Bool) := if s then c.a else c.b
abbrev Index (c : Code) := Fin c.n ⊕ Fin c.z
abbrev Base (c : Code) := Index c × Bool
abbrev Lit (c : Code) := Base c × Bool
abbrev Word (c : Code) := List (Lit c)
abbrev Block (c : Code) := {w : Word c // 2 ≤ w.length ∧ w.length ≤ c.r}
abbrev Var (c : Code) := Base c ⊕ Block c
abbrev Env (c : Code) (R : Type) := Var c → R
abbrev Form (c : Code) := (R : Type) → Gates.F2Ops R → Env c R → R

variable {c : Code} {R : Type}
def indices (c : Code) : List (Index c) :=
  (List.finRange c.n).map Sum.inl ++ (List.finRange c.z).map Sum.inr

def sideWord (s : Bool) (xs : List (Index c)) : Word c := xs.map fun i => ((i,s),false)

def joinBlocks (bs : List (Block c)) : Word c := bs.flatMap Subtype.val

/-- A top row replaces the first floor(k/r) full r-blocks, keeping the
    remainder as literals. Short uncompressed rows permit weakenings. -/
structure Top (c : Code) where
  side : Bool
  xs : List (Index c)
  sub : xs.Sublist (indices c)
  size : xs.length = width c side
  bs : List (Block c)
  tail : Word c
  split : joinBlocks bs ++ tail = sideWord side xs
  full : ∀ b ∈ bs, b.val.length = c.r
  shape : (c.r = 1 ∧ bs = []) ∨ (2 ≤ c.r ∧ tail.length < c.r)
  extra : Word c
  short : extra = [] ∨ (2 ≤ c.r ∧ bs = [] ∧ tail.length + extra.length ≤ c.r+1)

/-- Boolean, real XOR/equality, actual prefix-guarded definition clauses,
    and top threshold slots. Each slot is a distinct source indeterminate. -/
inductive Atom (c : Code) where
  | var (i : Var c)
  | boolean (i : Var c)
  | pair (i : Index c) (sg : Bool) (w : Word c) (h : w.length < c.r)
  | guard (b : Block c) (p : Word c) (x : Lit c) (t : Word c) (h : b.val = p ++ x::t)
  | last (b : Block c)
  | top (t : Top c)

def lit (o : F2Ops R) (e : Env c R) (x : Lit c) : R :=
  if x.2 then o.a o.u (e (.inl x.1)) else e (.inl x.1)

def term (w : Word c) : Form c := fun _ o e => evMono o.u o.m (lit o e) w

def wire (bs : List (Block c)) : Form c := fun _ o e => evMono o.u o.m (fun b => e (.inr b)) bs

def pairWord (i : Index c) (sg : Bool) (w : Word c) : Word c :=
  ((i,true),sg) :: ((i,false), if i.isLeft then sg else !sg) :: w

def strong (o : F2Ops R) (e : Env c R) : Atom c → R
  | .var i => e i
  | .boolean i => o.m (e i) (o.a o.u (e i))
  | .pair i sg w _ => term (pairWord i sg w) R o e
  | .guard b p x _ _ => o.m (e (.inr b)) (o.m (term p R o e) (o.a o.u (lit o e x)))
  | .last b => o.m (o.a o.u (e (.inr b))) (term b.val R o e)
  | .top t => o.m (wire t.bs R o e) (term (t.tail ++ t.extra) R o e)

def weak (o : F2Ops R) (e : Env c R) : Atom c → R
  | .var i => e i
  | _ => o.z

def certEval (o : F2Ops R) (e : Atom c → R) (p : Source (Atom c)) :=
  evSource o.z o.u o.a o.m e p

/-- Ordinary (not Boolean-quotient) identities, since both hold in every
    commutative characteristic-two algebra, including a free polynomial ring.
    All words are allowed, including nonlinear products of slots. -/
def HasRef (c : Code) (d : Nat) : Prop :=
  ∃ p : Source (Atom c), (∀ w ∈ p, w.length ≤ d) ∧
    (∀ R (o : F2Ops R) (e : Env c R), certEval o (strong o e) p = o.u) ∧
    (∀ R (o : F2Ops R) (e : Env c R), certEval o (weak o e) p = o.z)

def Exact (c : Code) (k : Nat) : Prop := HasRef c k ∧ ∀ d, HasRef c d → k ≤ d

def Fits (r k : Nat) := k / r + k % r ≤ r+1

def Within (c : Code) : Prop :=
  (∀ t : Top c, t.bs.length + t.tail.length + t.extra.length ≤ c.r + 1) ∧
  (∀ b : Block c, b.val.length + 1 ≤ c.r + 1) ∧
  (∀ w : Word c, w.length < c.r → 2 + w.length ≤ c.r + 1)

def booleanF2 : F2Ops Bool where
  z := false
  u := true
  a := xor
  m := (· && ·)
  az := by decide
  aa := by decide
  ac := by decide
  self := by decide
  mu := by decide
  mz := by decide
  ma := by decide
  mc := by decide
  dist := by decide

def Defines (x : Base c → Bool) (y : Env c Bool) : Prop :=
  (∀ i, y (.inl i) = x i) ∧
  (∀ b p l t h, strong booleanF2 y (.guard b p l t h) = false) ∧
  (∀ b, strong booleanF2 y (.last b) = false)

/-- Every input extends uniquely through the real definition clauses. Each
    top row then realizes its original threshold product times its weakening. -/
def Conservative (c : Code) : Prop :=
  ∀ x : Base c → Bool, ∃ y : Env c Bool, Defines x y ∧
    (∀ z, Defines x z → z = y) ∧
    ∀ t : Top c, strong booleanF2 y (.top t) =
      term (sideWord t.side t.xs ++ t.extra) Bool booleanF2 y

end TwoTail


