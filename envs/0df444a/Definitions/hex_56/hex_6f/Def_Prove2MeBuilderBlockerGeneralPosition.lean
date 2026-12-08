-- Prove2me | Definitions.hex_56.hex_6f.Def_Prove2MeBuilderBlockerGeneralPosition
-- name    : Prove2MeBuilderBlockerGeneralPosition
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:06:01.599904+00:00
-- url     : https://prove2.me/theorems/566fecb5-6503-50e3-af8b-ca6f69ab9c7e
-- title:
--   PSPACE-completeness for both starters of Builder–Blocker general position — definitions
-- statement:
--   The computational model is Mathlib’s deterministic finite-state Post-Turing machine with blank, binary input symbols and a finite work alphabet. Configurations track the actual two-way head coordinate. A polynomial-time reduction halts with its binary output on the right of the final head. Polynomial space bounds all head coordinates along each terminating run. NP uses polynomial-length binary certificates and deterministic polynomial-time verification. Graphs are encoded by a self-delimiting order and their full binary adjacency matrix. General position forbids three distinct members along one shortest walk. Diameter two requires all pairs to be at distance at most two and some pair to be at distance two. From the empty set, each turn adds one new vertex while maintaining general position. Builder needs the threshold and therefore chooses existentially; Blocker chooses universally for the forcing predicate. The terminal score is the cardinality. At most n turns are possible.
-- source:
--   Klavžar, Tian and Tuite, arXiv Conjecture 5.5 and published Conjecture 11, https://arxiv.org/abs/2310.19949v2

import Mathlib

namespace Prove2MeBuilderBlockerGeneralPosition

open Turing

abbrev Alphabet (extra : ℕ) := Option (Bool ⊕ Fin extra)

structure Machine where
  extra : ℕ
  states : ℕ
  δ : TM0.Machine (Alphabet extra) (Fin (states+1))
  accept : Fin (states+1) → Bool

abbrev Configuration (M : Machine) :=
  TM0.Cfg (Alphabet M.extra) (Fin (M.states+1)) × ℤ

def symbol (extra : ℕ) (b : Bool) : Alphabet extra := some (.inl b)

def headAfter {extra : ℕ} (a : TM0.Stmt (Alphabet extra)) (head : ℤ) : ℤ :=
  match a with
  | .move .left => head-1
  | .move .right => head+1
  | .write _ => head

def next (M : Machine) (s : Option (Configuration M)) : Option (Configuration M) := do
  let (c,head) ← s
  let (_,a) ← M.δ c.q c.Tape.head
  let c' ← TM0.step M.δ c
  return (c',headAfter a head)

def run (M : Machine) (w : List Bool) (t : ℕ) : Option (Configuration M) :=
  ((next M)^[t]) (some (TM0.init (w.map (symbol M.extra)),0))

def Halted (M : Machine) (w : List Bool) (t : ℕ) (c : Configuration M) : Prop :=
  run M w t=some c ∧ M.δ c.1.q c.1.Tape.head=none

def Output (M : Machine) (c : Configuration M) (w : List Bool) : Prop :=
  ∀ i : ℕ, c.1.Tape.right₀.nth i=(w[i]?).map (symbol M.extra)

def polynomial (C d n : ℕ) : ℕ := C*(n+1)^d

def TimeComputed (f : List Bool → List Bool) : Prop :=
  ∃ M : Machine, ∃ C d : ℕ, ∀ w : List Bool,
    ∃ t : ℕ, t ≤ polynomial C d w.length ∧ ∃ c, Halted M w t c ∧ Output M c (f w)

def Reduces (L K : Set (List Bool)) : Prop :=
  ∃ f : List Bool → List Bool, TimeComputed f ∧ ∀ w, w ∈ L ↔ f w ∈ K

def InP (L : Set (List Bool)) : Prop :=
  ∃ M : Machine, ∃ C d : ℕ, ∀ w : List Bool,
    ∃ t : ℕ, t ≤ polynomial C d w.length ∧ ∃ c, Halted M w t c ∧
      (M.accept c.1.q=true ↔ w ∈ L)

def InPSPACE (L : Set (List Bool)) : Prop :=
  ∃ M : Machine, ∃ C d : ℕ, ∀ w : List Bool, ∃ t : ℕ, ∃ c,
    Halted M w t c ∧ (M.accept c.1.q=true ↔ w ∈ L) ∧
    ∀ s : ℕ, s ≤ t → ∀ c' : Configuration M, run M w s=some c' →
      c'.2.natAbs ≤ polynomial C d w.length

def PSPACEComplete (L : Set (List Bool)) : Prop :=
  InPSPACE L ∧ ∀ K : Set (List Bool), InPSPACE K → Reduces K L

def unary (n : ℕ) : List Bool := List.replicate n true++[false]

def pair (u v : List Bool) : List Bool := unary u.length++u++v

def InNP (L : Set (List Bool)) : Prop :=
  ∃ K : Set (List Bool), InP K ∧ ∃ C d : ℕ, ∀ w : List Bool, w ∈ L ↔
    ∃ cert : List Bool, cert.length ≤ polynomial C d w.length ∧ pair w cert ∈ K

def NPComplete (L : Set (List Bool)) : Prop :=
  InNP L ∧ ∀ K : Set (List Bool), InNP K → Reduces K L

noncomputable def graphCode {n : ℕ} (G : SimpleGraph (Fin n)) : List Bool := by
  classical
  exact unary n++(List.ofFn (fun u : Fin n => List.ofFn (fun v : Fin n => decide (G.Adj u v)))).flatten

def Walk {n : ℕ} (E : Fin n → Fin n → Prop) (u v : Fin n) (d : ℕ) : Prop :=
  ∃ p : Fin (d+1) → Fin n, p 0=u ∧ p (Fin.last d)=v ∧
    ∀ i : Fin d, E (p i.castSucc) (p i.succ)

def GeneralPosition {n : ℕ} (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → u ≠ w → v ≠ w →
    ¬ ∃ a b, Walk E u v a ∧ Walk E v w b ∧ ∀ d, Walk E u w d → a+b ≤ d

def DiameterTwo {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  (∃ u v, u ≠ v ∧ ¬ G.Adj u v) ∧
  ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v

def Legal {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) : Prop :=
  v ∉ S ∧ GeneralPosition G.Adj (insert v S)

def Force {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    ℕ → Bool → Finset (Fin n) → Prop
  | 0, _, S => k ≤ S.card
  | fuel+1, builderTurn, S =>
    ((¬ ∃ v, Legal G S v) ∧ k ≤ S.card) ∨
    ((∃ v, Legal G S v) ∧ if builderTurn then
      ∃ v, Legal G S v ∧ Force G k fuel false (insert v S)
    else ∀ v, Legal G S v → Force G k fuel true (insert v S))

def language (builderStarts : Bool) : Set (List Bool) :=
  {w | ∃ n k : ℕ, ∃ G : SimpleGraph (Fin n),
    w=graphCode G++unary k ∧ DiameterTwo G ∧ Force G k n builderStarts ∅}

end Prove2MeBuilderBlockerGeneralPosition


