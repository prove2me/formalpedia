-- Prove2me | Definitions.hex_82.hex_e2.Def_Prove2MeLowerOrientedGeneralPositionComplexity
-- name    : Prove2MeLowerOrientedGeneralPositionComplexity
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:46.09635+00:00
-- url     : https://prove2.me/theorems/82e2f323-1580-54fe-bac7-f31131ee4541
-- title:
--   NP-completeness of deciding whether an orientation has general-position number two — definitions
-- statement:
--   The computational model is Mathlib’s deterministic finite-state Post-Turing machine with blank, binary input symbols and a finite work alphabet. Configurations track the actual two-way head coordinate. A polynomial-time reduction halts with its binary output on the right of the final head. Polynomial space bounds all head coordinates along each terminating run. NP uses polynomial-length binary certificates and deterministic polynomial-time verification. Graphs are encoded by a self-delimiting order and their full binary adjacency matrix. General position forbids three distinct members along one shortest walk. Diameter two requires all pairs to be at distance at most two and some pair to be at distance two. The orientation assigns one direction to each edge. On at least two vertices any two-element set is in general position, so all such sets having at most two elements gives exact value two. A planar drawing uses actual continuous injective arcs with intersections only at common endpoints. The Hamiltonian path is an ordering of all vertices with adjacent successive vertices.
-- source:
--   Chandran–Di Stefano–Erskine–Haritha–Thomas–Tuite, Conjecture 5.3, https://arxiv.org/html/2604.15909v1#S5.Thmtheorem3

import Mathlib

namespace Prove2MeLowerOrientedGeneralPositionComplexity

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

noncomputable def degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Set.ncard (G.neighborSet v)

def Orientation {n : ℕ} (G : SimpleGraph (Fin n)) (E : Fin n → Fin n → Prop) : Prop :=
  ∀ u v, (G.Adj u v ↔ E u v ∨ E v u) ∧ ¬ (E u v ∧ E v u)

def CanOrientTwo {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  2 ≤ n ∧ ∃ E : Fin n → Fin n → Prop, Orientation G E ∧
    ∀ S : Finset (Fin n), GeneralPosition E S → S.card ≤ 2

def HamiltonPath {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ i j : Fin n, j.val=i.val+1 → G.Adj (p i) (p j)

abbrev Plane := ℝ × ℝ
abbrev Interval := Set.Icc (0 : ℝ) 1
abbrev Edges {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {e : Fin n × Fin n | e.1 < e.2 ∧ G.Adj e.1 e.2}

def Planar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ loc : Fin n → Plane, Function.Injective loc ∧
  ∃ arc : Edges G → Interval → Plane,
    (∀ e, Continuous (arc e) ∧ Function.Injective (arc e) ∧
      arc e ⟨0,by norm_num⟩=loc e.val.1 ∧ arc e ⟨1,by norm_num⟩=loc e.val.2) ∧
    (∀ e t v, arc e t=loc v → (t.val=0 ∧ v=e.val.1) ∨ (t.val=1 ∧ v=e.val.2)) ∧
    ∀ e f, e ≠ f → ∀ t s, arc e t=arc f s → ∃ v, arc e t=loc v

def CubicWithTwoLeaves {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  Set.ncard {v | degree G v=1}=2 ∧ ∀ v, degree G v=1 ∨ degree G v=3

def Bipartite {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ col : Fin n → Bool, ∀ u v, G.Adj u v → col u ≠ col v

def language : Set (List Bool) :=
  {w | ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), w=graphCode G ∧ CanOrientTwo G}

def restrictedLanguage : Set (List Bool) :=
  {w | ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), w=graphCode G ∧ CanOrientTwo G ∧
    Planar G ∧ Bipartite G ∧ CubicWithTwoLeaves G}

end Prove2MeLowerOrientedGeneralPositionComplexity


