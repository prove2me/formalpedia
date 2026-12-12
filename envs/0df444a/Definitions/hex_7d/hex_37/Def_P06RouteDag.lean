-- Prove2me | Definitions.hex_7d.hex_37.Def_P06RouteDag
-- name    : P06RouteDag
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T05:22:40.521758+00:00
-- url     : https://prove2.me/theorems/7d37dffb-236c-5f60-be0d-ccac7d07d2fa
-- title:
--   Frontier schedules for shared binary routing CNFs and ordinary IPS sources
-- statement:
--   A schedule starts with the single active root wire 0. Its finite frontier may be permuted. Each instruction consumes its listed input wires and puts freshly numbered outputs onto the frontier. A fork sends the active wire through two standard AND gates controlled by opposite literals of one query. Merges use all four forbidden tuples of an XOR gate, copies use equality, and a leaf has a private unit and a conditional clause. The schedule ends with an empty frontier. A source polynomial is a sum of words in variables, Boolean generators, the initial unit, and the actual clauses of the schedule. Degree is bounded by word length before substitution; identities are tested in all commutative characteristic-two algebras.
-- source:
--   Shared binary routing by local gate balances, 11 December 2026; explicit schedule formulation and four-point degree obstruction.

import Std

namespace ActiveRoute.Gates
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
end ActiveRoute.Gates

namespace ActiveRoute.Template
variable {α R : Type}
abbrev Source (α : Type) := List (List α)
def evMono (one : R) (mul : R → R → R) (e : α → R) (m : List α) : R :=
  (m.map e).foldr mul one
def evSource (zero one : R) (add mul : R → R → R) (e : α → R) (p : Source α) : R :=
  (p.map (evMono one mul e)).foldr add zero
end ActiveRoute.Template

namespace ActiveRoute
open Gates Template

/-- A topologically scheduled, shared binary routing graph. Wires are
    consumed once, but branches can reconverge through XOR merges. -/
inductive Action where
  | fork (v query : Nat)
  | merge (v w : Nat)
  | copy (v : Nat)
  | leaf (v : Nat)

def inputs : Action → List Nat
  | .fork v _ | .copy v | .leaf v => [v]
  | .merge v w => [v,w]

def outputs (m : Nat) : Action → List Nat
  | .fork _ _ => [m,m+1]
  | .copy _ | .merge _ _ => [m]
  | .leaf _ => []

abbrev Network := List (Nat × Action)
inductive Schedule : Nat → List Nat → Network → Prop where
  | done (m : Nat) : Schedule m [] []
  | reorder {m : Nat} {l l' : List Nat} {g : Network} (p : l.Perm l')
      (h : Schedule m l' g) : Schedule m l g
  | step {m : Nat} {a : Action} {rest : List Nat} {g : Network}
      (old : ∀ i ∈ inputs a, i < m)
      (h : Schedule (m+(outputs m a).length) (outputs m a ++ rest) g) :
      Schedule m (inputs a ++ rest) ((m,a)::g)

inductive Var where
  | signal (v : Nat)
  | query (q : Nat)
  | leaf (v : Nat)

inductive Clause where
  | andA (w v : Nat)
  | andB (w q : Nat) (neg : Bool)
  | andC (w v q : Nat) (neg : Bool)
  | parity (w v t : Nat) (b c : Bool)
  | same (w v : Nat) (b : Bool)
  | unit (v : Nat)
  | endAt (v : Nat)

def rows : Nat × Action → List Clause
  | (m,.fork v q) => [.andA m v, .andB m q false, .andC m v q false,
      .andA (m+1) v, .andB (m+1) q true, .andC (m+1) v q true]
  | (m,.merge v w) => [.parity m v w false false,.parity m v w false true,
      .parity m v w true false,.parity m v w true true]
  | (m,.copy v) => [.same m v false,.same m v true]
  | (_,.leaf v) => [.unit v,.endAt v]

abbrev Env (R : Type) := Var → R
variable {R : Type}

def sign (o : F2Ops R) (b : Bool) (x : R) := if b then o.a o.u x else x

def value (o : F2Ops R) (e : Env R) : Clause → R
  | .andA w v => o.m (e (.signal w)) (o.a o.u (e (.signal v)))
  | .andB w q b => o.m (e (.signal w)) (o.a o.u (sign o b (e (.query q))))
  | .andC w v q b => o.m (o.a o.u (e (.signal w))) (o.m (e (.signal v)) (sign o b (e (.query q))))
  | .parity w v t b c => o.m (sign o (!b) (e (.signal v)))
      (o.m (sign o (!c) (e (.signal t))) (sign o (xor b c) (e (.signal w))))
  | .same w v b => o.m (sign o (!b) (e (.signal v))) (sign o b (e (.signal w)))
  | .unit v => o.a o.u (e (.leaf v))
  | .endAt v => o.m (e (.signal v)) (e (.leaf v))

inductive Atom (g : Network) where
  | var (v : Var)
  | boolean (v : Var)
  | start
  | slot (c : Clause) (legal : c ∈ g.flatMap rows)

variable {g : Network}
def strong (o : F2Ops R) (e : Env R) : Atom g → R
  | .var v => e v
  | .boolean v => o.m (e v) (o.a o.u (e v))
  | .start => o.a o.u (e (.signal 0))
  | .slot c _ => value o e c

def weak (o : F2Ops R) (e : Env R) : Atom g → R
  | .var v => e v
  | _ => o.z

def eval (o : F2Ops R) (a : Atom g → R) (p : Source (Atom g)) :=
  evSource o.z o.u o.a o.m a p

def Refutation (p : Source (Atom g)) (d : Nat) :=
  (∀ w ∈ p, w.length ≤ d) ∧
  (∀ R (o : F2Ops R) (e : Env R), eval o (strong o e) p = o.u) ∧
  (∀ R (o : F2Ops R) (e : Env R), eval o (weak o e) p = o.z)

def Exact (g : Network) :=
  (∃ p : Source (Atom g), p.length ≤ 6*g.length+1 ∧ Refutation p 2) ∧
  ∀ d (p : Source (Atom g)), Refutation p d → 2 ≤ d

end ActiveRoute


