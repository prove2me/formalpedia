-- Prove2me | Definitions.hex_51.hex_86.Def_P06FirstOne
-- name    : P06FirstOne
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T05:13:54.899168+00:00
-- url     : https://prove2.me/theorems/5186d139-c7b0-56c7-8ae0-4ef1dc95a734
-- title:
--   First-one selector contradictions and prefix-only 3-CNF recoding
-- statement:
--   For $k$ selector bits, the branches are the all-zero assignment and the $k$ possible first-one positions. The corresponding condition polynomials are $D_0=\prod_i(1+s_i)$ and $D_i=s_i\prod_{j<i}(1+s_j)$. Their slots are $D_i x_i$ and $1+x_i$. The extended version computes just the zero prefixes using a start unit and three actual AND clauses per step. Each system also includes a Boolean slot for each of its variables. A source is a finite sum of words, measured by word length before substitution. Universal characteristic-two evaluation expresses ordinary identities, not merely truth tables.
-- source:
--   First-one selector family, ordinary IPS source-degree calculations, 11 December 2026. This formalization uses a two-bit restriction for the re-encoded lower bound.

import Std

namespace FirstHit.Gates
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
end FirstHit.Gates

namespace FirstHit.Template
variable {α R : Type}
abbrev Source (α : Type) := List (List α)
def evMono (one : R) (mul : R → R → R) (e : α → R) (m : List α) : R :=
  (m.map e).foldr mul one
def evSource (zero one : R) (add mul : R → R → R) (e : α → R) (p : Source α) : R :=
  (p.map (evMono one mul e)).foldr add zero
end FirstHit.Template

namespace FirstHit
open Gates Template
abbrev Branch (k : Nat) := Option (Fin k)

/-- The all-zero branch is `none`; `some i` selects the first one at i.
    The extra prefix variables exist only in the re-encoded system. -/
inductive Var (k : Nat) (ext : Bool) where
  | s (i : Fin k)
  | x (i : Branch k)
  | p (h : ext = true) (i : Fin (k+1))

inductive Atom (k : Nat) (ext : Bool) where
  | var (v : Var k ext)
  | boolean (v : Var k ext)
  | unit (j : Branch k)
  | cond (j : Branch k)
  | start (h : ext = true)
  | gateA (h : ext = true) (i : Fin k)
  | gateB (h : ext = true) (i : Fin k)
  | gateC (h : ext = true) (i : Fin k)

variable {k : Nat} {ext : Bool} {R : Type}
abbrev Env (k : Nat) (ext : Bool) (R : Type) := Var k ext → R

def pre (o : F2Ops R) (x : Env k ext R) : (n : Nat) → n ≤ k → R
  | 0, _ => o.u
  | n+1, h => o.m (pre o x n (by omega)) (o.a o.u (x (.s ⟨n,h⟩)))

def atPrefix (o : F2Ops R) (x : Env k ext R) (n : Nat) (h : n ≤ k) : R :=
  if he : ext = true then x (.p he ⟨n,by omega⟩) else pre o x n h

def guard (o : F2Ops R) (x : Env k ext R) : Branch k → R
  | none => atPrefix o x k (by omega)
  | some i => o.m (atPrefix o x i.val (by omega)) (x (.s i))

/-- Ordinary violation polynomials of all listed clauses, including all
    Boolean generators. No algebraic equation replaces the three AND slots. -/
def strong (o : F2Ops R) (x : Env k ext R) : Atom k ext → R
  | .var v => x v
  | .boolean v => o.m (x v) (o.a o.u (x v))
  | .unit j => o.a o.u (x (.x j))
  | .cond j => o.m (guard o x j) (x (.x j))
  | .start h => o.a o.u (x (.p h 0))
  | .gateA h i => o.m (x (.p h i.succ)) (o.a o.u (x (.p h i.castSucc)))
  | .gateB h i => o.m (x (.p h i.succ)) (x (.s i))
  | .gateC h i => o.m (o.a o.u (x (.p h i.succ)))
      (o.m (x (.p h i.castSucc)) (o.a o.u (x (.s i))))

def weak (o : F2Ops R) (x : Env k ext R) : Atom k ext → R
  | .var v => x v
  | _ => o.z

def eval (o : F2Ops R) (a : Atom k ext → R) (p : Source (Atom k ext)) :=
  evSource o.z o.u o.a o.m a p

/-- One source polynomial must satisfy both identities in all commutative
    characteristic-two algebras (in particular the ordinary free ring).
    Degree is measured before substitution; arbitrary powers and products
    of the actual violation slots are allowed. -/
def Refutes (k : Nat) (ext : Bool) (d : Nat) : Prop :=
  ∃ p : Source (Atom k ext), (∀ w ∈ p, w.length ≤ d) ∧
    (∀ R (o : F2Ops R) (x : Env k ext R), eval o (strong o x) p = o.u) ∧
    (∀ R (o : F2Ops R) (x : Env k ext R), eval o (weak o x) p = o.z)

def Exact (k : Nat) (ext : Bool) (m : Nat) :=
  Refutes k ext m ∧ ∀ d, Refutes k ext d → m ≤ d

def bits : F2Ops Bool where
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

def extend (x : Env k false Bool) (p : Fin (k+1) → Bool) : Env k true Bool
  | .s i => x (.s i)
  | .x j => x (.x j)
  | .p _ i => p i

def Defines (x : Env k false Bool) (p : Fin (k+1) → Bool) : Prop :=
  let y := extend x p
  strong bits y (.start rfl) = false ∧ ∀ i,
    strong bits y (.gateA rfl i) = false ∧ strong bits y (.gateB rfl i) = false ∧
    strong bits y (.gateC rfl i) = false

def Conservative (k : Nat) : Prop := ∀ x : Env k false Bool,
  ∃ p, Defines x p ∧ (∀ q, Defines x q → q = p) ∧
    ∀ j, strong bits (extend x p) (.cond j) = strong bits x (.cond j)

end FirstHit


