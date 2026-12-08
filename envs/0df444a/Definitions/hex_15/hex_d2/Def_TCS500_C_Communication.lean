-- Prove2me | Definitions.hex_15.hex_d2.Def_TCS500_C_Communication
-- name    : TCS500_C_Communication
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:12.815231+00:00
-- url     : https://prove2.me/theorems/15d22b9f-c7ab-5b78-9ef4-23331da5ebf3
-- title:
--   TCS500 · Communication complexity and density
-- statement:
--   Defines two-party communication experiments, resource bounds, and density-sensitive communication predicates.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-5326, TCS-6450.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Communication.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/DensityCommunication.lean

import Definitions.hex_a5.hex_52.Def_TCS500_B_Query
import Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupC/Communication.lean -/
section
namespace Atlas500.GroupC
noncomputable section
open AtlasA

def masked {q} (own : Cube q) (party : Bool) (v : Cube q) : Cube q := fun i => if own i = party then v i else false
def qApply {q} (U : Cube q → Cube q → ℂ) (v : Cube q → ℂ) (i : Cube q) := ∑ j, U i j * v j
def normSq {q} (v : Cube q → ℂ) := ∑ i, Complex.normSq (v i)
def localOp {q} (U : Cube q → Cube q → ℂ) (own : Cube q) (party : Bool) := by
  classical exact (∀ v, normSq (qApply U v)=normSq v) ∧ ∃ V : Cube q → Cube q → ℂ,
    ∀ i j, U i j = if masked own (!party) i = masked own (!party) j
      then V (masked own party i) (masked own party j) else 0

inductive QRounds {p r q : ℕ} : ℕ → Cube q → (Fin p → Fin r → Cube q → ℂ) → (Fin p → Fin r → ℝ) → Prop
  | endRound {own state} (UA : Fin p → Cube q → Cube q → ℂ) (UB : Fin r → Cube q → Cube q → ℂ)
      (out : Fin q) : own out = true → (∀ x, localOp (UA x) own false) → (∀ y, localOp (UB y) own true) →
      QRounds 0 own state (fun x y => ∑ i ∈ Finset.univ.filter (fun i : Cube q => i out),
        Complex.normSq (qApply (UB y) (qApply (UA x) (state x y)) i))
  | pass {t own state accept} (i : Fin q) (UA : Fin p → Cube q → Cube q → ℂ) (UB : Fin r → Cube q → Cube q → ℂ) :
      (∀ x, localOp (UA x) own false) → (∀ y, localOp (UB y) own true) →
      QRounds t (Function.update own i (!(own i))) (fun x y => qApply (UB y) (qApply (UA x) (state x y))) accept →
      QRounds (t+1) own state accept
def qCost {p r} (f : Fin p → Fin r → Bool) := sInf {t : ℕ | ∃ (q : ℕ) (own : Cube q)
    (start : Cube q → ℂ) (accept : Fin p → Fin r → ℝ),
  normSq start=1 ∧ QRounds t own (fun _ _ => start) accept ∧
    ∀ x y, (if f x y then accept x y else 1-accept x y) ≥ 2/3}
def TCS6450 : Prop := ∃ C k : ℕ, 1 ≤ C ∧ 1 ≤ k ∧ ∀ p r : ℕ, 1 ≤ p → 1 ≤ r → ∀ f : Fin p → Fin r → Bool,
  randomizedCost f ≤ C*(qCost f+1)^k

def trace {X Y Z : Type} (x : X) (y : Y) : Protocol X Y Z → Bits × Z
  | .stop z => ([],z)
  | .alice f a b => let v := f x; let r := if v then trace x y b else trace x y a; (v::r.1,r.2)
  | .bob f a b => let v := f y; let r := if v then trace x y b else trace x y a; (v::r.1,r.2)
abbrev Trans := Bits × Bits
abbrev Observed := Option Trans
abbrev OPair := Observed × Observed
structure MessageGame (n : ℕ) where
  publicCoins : ℕ
  aliceCoins : ℕ
  bobCoins : ℕ
  tree : Cube publicCoins → Protocol (Cube n × Cube aliceCoins) (Cube n × Cube bobCoins)
    (((Cube n × Cube aliceCoins) → Observed) × ((Cube n × Cube bobCoins) → Observed))
abbrev Sample {n} (G : MessageGame n) := ((Cube n × Cube n) × Cube G.publicCoins) × (Cube G.aliceCoins × Cube G.bobCoins)
def joint {n} (G : MessageGame n) (μ : Cube n × Cube n → ℝ) (z : Sample G) :=
  μ z.1.1 / (2:ℝ)^(G.publicCoins+G.aliceCoins+G.bobCoins)
def traceG {n} (G : MessageGame n) (z : Sample G) : Trans × OPair :=
  let a := (z.1.1.1,z.2.1); let b := (z.1.1.2,z.2.2)
  let r := trace a b (G.tree z.1.2)
  ((List.ofFn z.1.2,r.1),r.2.1 a,r.2.2 b)
def atom {A B : Type} [Fintype A] (μ : A → ℝ) (f : A → B) (b : B) : ℝ := by
  classical exact ∑ a ∈ Finset.univ.filter (fun i => f i=b), μ a
def entropy {A B : Type} [Fintype A] (μ : A → ℝ) (f : A → B) : ℝ := by
  classical exact ∑ b ∈ Finset.univ.image f, (atom μ f b)*log₂ (1/atom μ f b)
def infoCost {n} (G : MessageGame n) (μ : Cube n × Cube n → ℝ) :=
  let p := joint G μ
  let T (z : Sample G) := (traceG G z).1
  let x (z : Sample G) := z.1.1.1
  let y (z : Sample G) := z.1.1.2
  let XY (z : Sample G) := z.1.1
  let full := entropy p (fun z => (XY z,T z))
  2*entropy p XY - entropy p x - entropy p y + entropy p (fun z => (x z,T z)) + entropy p (fun z => (y z,T z)) - 2*full
def simError {n} (G H : MessageGame n) (μ : Cube n × Cube n → ℝ) : ℝ := by
  classical
  let f (z : Sample G) := (z.1.1, some (traceG G z).1, some (traceG G z).1)
  let g (z : Sample H) := (z.1.1,(traceG H z).2)
  exact (∑ v ∈ Finset.univ.image f ∪ Finset.univ.image g,
    |atom (joint G μ) f v - atom (joint H μ) g v|)/2
def TCS5326 : Prop := ∃ K : ℝ, 1 ≤ K ∧ ∀ n, 1 ≤ n → ∀ μ : Cube n × Cube n → ℝ, law μ →
  ∀ G : MessageGame n, ∃ H : MessageGame n, simError G H μ ≤ 1/100 ∧
    ∀ z : Sample H, (((traceG H z).1.2.length:ℕ):ℝ) ≤ K*(infoCost G μ+1)*⌈log₂ (n+2)⌉₊

end
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/DensityCommunication.lean -/
section
namespace Atlas500.GroupC.DensityCommunication
open AtlasA Atlas500.B
noncomputable section
open Classical

abbrev Wires {w : Nat} (s : Finset (Fin w)) := s → Bool
def restrictTo {w} (s : Finset (Fin w)) (v : Atlas500.B.Cube w) : Wires s := fun i => v i.1
def jointStep {w} {s : Finset (Fin w)} (A : Channel (Wires s) (Wires s))
    (B : Channel (Wires sᶜ) (Wires sᶜ)) (ρ : QM (Atlas500.B.Cube w)) : QM (Atlas500.B.Cube w) :=
  fun i j => ∑ u, ∑ v, ρ u v *
    A (restrictTo s u,restrictTo s i) (restrictTo s v,restrictTo s j) *
    B (restrictTo sᶜ u,restrictTo sᶜ i) (restrictTo sᶜ v,restrictTo sᶜ j)

def bobReads {w} (s : Finset (Fin w)) (E : QM (Wires sᶜ)) (ρ : QM (Atlas500.B.Cube w)) : ℝ :=
  (∑ i, ∑ j, if restrictTo s i = restrictTo s j
    then ρ i j * E (restrictTo sᶜ j) (restrictTo sᶜ i) else 0).re

inductive Rounds {p r w : Nat} : Nat → Finset (Fin w) →
    (Fin p → Fin r → QM (Atlas500.B.Cube w)) → (Fin p → Fin r → ℝ) → Prop
 | done {s ρ} (E : Fin r → QM (Wires sᶜ)) (he : ∀ y, effect (E y)) :
    Rounds 0 s ρ (fun x y => bobReads s (E y) (ρ x y))
 | send {t s ρ acc} (wire : Fin w) (A : Fin p → Channel (Wires s) (Wires s))
    (B : Fin r → Channel (Wires sᶜ) (Wires sᶜ)) (ha : ∀ x, cptp (A x)) (hb : ∀ y, cptp (B y)) :
    Rounds t (if wire∈s then s.erase wire else insert wire s)
      (fun x y => jointStep (A x) (B y) (ρ x y)) acc → Rounds (t+1) s ρ acc

def quantumCost {p r} (f : Fin p → Fin r → Bool) := sInf {t : Nat |
  ∃ (w : Nat) (s : Finset (Fin w)) (ρ : QM (Atlas500.B.Cube w)) (acc : Fin p → Fin r → ℝ), state ρ ∧
    Rounds t s (fun _ _ => ρ) acc ∧ ∀ x y, (if f x y then acc x y else 1-acc x y)≥2/3}

/-- With finite input spaces and bounded communication, fixing all private and public
coins gives one of finitely many deterministic input/output behaviours. Any probability law
on such trees can be sampled from shared fair bits with unrestricted local computation. -/
def classicalCost {p r} (f : Fin p → Fin r → Bool) := sInf {t : Nat |
  ∃ (m : Nat) (prob : Fin m → ℝ) (trees : Fin m → Protocol (Fin p) (Fin r) (Fin r → Bool)),
    (∀ j, 0≤prob j) ∧ ∑ j, prob j=1 ∧
    (∀ j x y, ((trees j).run x y).1≤t) ∧ ∀ x y,
    2/3 ≤ ∑ j, if ((trees j).run x y).2 y=f x y then prob j else 0}

def polynomialRelation : Prop := ∃ C k : Nat, 1≤C ∧ 1≤k ∧
  ∀ p r : Nat, 1≤p → 1≤r → ∀ f : Fin p → Fin r → Bool,
    classicalCost f ≤ C * (quantumCost f + 1)^k
end
end Atlas500.GroupC.DensityCommunication
end


/-- The TCS-5326 predicate from this collection of definitions. -/
noncomputable def TCS500_C_Communication := @Atlas500.GroupC.TCS5326


