-- Prove2me | Definitions.hex_1b.hex_f0.Def_Prove2MeMobileGeneralPositionComplexity
-- name    : Prove2MeMobileGeneralPositionComplexity
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:08.625381+00:00
-- url     : https://prove2.me/theorems/1bf0afbf-87e3-5a15-b8ee-43c89974aea4
-- title:
--   PSPACE-completeness of mobile general-position cover problems — definitions
-- statement:
--   The computational model is Mathlib’s deterministic finite-state Post-Turing machine with blank, binary input symbols and a finite work alphabet. Configurations track the actual two-way head coordinate. A polynomial-time reduction halts with its binary output on the right of the final head. Polynomial space bounds all head coordinates along each terminating run. NP uses polynomial-length binary certificates and deterministic polynomial-time verification. Graphs are encoded by a self-delimiting order and their full binary adjacency matrix. General position forbids three distinct members along one shortest walk. Diameter two requires all pairs to be at distance at most two and some pair to be at distance two. In ordinary cover a move relocates one token along an edge to an empty vertex and all vertices must eventually appear in some occupied set. In complete cover persistent robot labels are injectively assigned to vertices at every time. A move changes one label position and every label must visit every vertex. The restricted language requires a strict majority of universal vertices.
-- source:
--   Klavžar and coauthors, Traversing a graph in general position, conclusions; General Position survey §6, https://arxiv.org/html/2501.19385v5#S6

import Mathlib

namespace Prove2MeMobileGeneralPositionComplexity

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

def UniversalMajority {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  n < 2*Set.ncard {u | ∀ v : Fin n, u ≠ v → G.Adj u v}

def CoversFrom {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Prop :=
  ∃ t : ℕ, ∃ S : Fin (t+1) → Finset (Fin n), S 0=A ∧
    (∀ i, GeneralPosition G.Adj (S i)) ∧
    (∀ i : Fin t, ∃ u v : Fin n,
      u ∈ S i.castSucc ∧ v ∉ S i.castSucc ∧ G.Adj u v ∧
      S i.succ=insert v ((S i.castSucc).erase u)) ∧
    ∀ v : Fin n, ∃ i, v ∈ S i

def CoversCompletely {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ t : ℕ, ∃ p : Fin (t+1) → (Fin k ↪ Fin n),
    (∀ i, GeneralPosition G.Adj (Finset.univ.image (p i))) ∧
    (∀ i : Fin t, ∃ r : Fin k, G.Adj (p i.castSucc r) (p i.succ r) ∧
      (∀ s : Fin k, s ≠ r → p i.castSucc s=p i.succ s)) ∧
    ∀ r : Fin k, ∀ v : Fin n, ∃ i, p i r=v

def thresholdLanguage : Set (List Bool) :=
  {w | ∃ n k : ℕ, ∃ G : SimpleGraph (Fin n),
    w=graphCode G++unary k ∧ DiameterTwo G ∧ UniversalMajority G ∧
    ∃ S : Finset (Fin n), k ≤ S.card ∧ CoversFrom G S}

def startLanguage : Set (List Bool) :=
  {w | ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), ∃ S : Finset (Fin n),
    w=graphCode G++List.ofFn (fun v : Fin n => decide (v ∈ S)) ∧
    DiameterTwo G ∧ UniversalMajority G ∧ CoversFrom G S}

def labelledLanguage : Set (List Bool) :=
  {w | ∃ n k : ℕ, ∃ G : SimpleGraph (Fin n),
    w=graphCode G++unary k ∧ DiameterTwo G ∧ UniversalMajority G ∧
    ∃ m : ℕ, k ≤ m ∧ CoversCompletely G m}

end Prove2MeMobileGeneralPositionComplexity


