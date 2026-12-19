-- Prove2me | Definitions.hex_38.hex_e0.Def_P06_DisjointIPSModel
-- name    : P06_DisjointIPSModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:46:59.844585+00:00
-- url     : https://prove2.me/theorems/38e0d7a5-043d-5ba0-a093-8f62cf3124e3
-- title:
--   Weighted input degree for ordinary polynomial IPS with disjoint component slots
-- statement:
--   Over F₂ each input has a natural weight and two ordinary polynomial substitutions. It either vanishes under the first substitution or is unchanged between substitutions. A certificate is an arbitrary polynomial in these inputs mapping to 0 and 1 respectively. The minimum is the infimum in ℕ ∪ {∞} of feasible weighted total degree bounds. A disjoint join tags both variables and inputs by their component. For a finite CNF, the inputs are exactly the permitted raw variables and one slot per clause and per Boolean axiom. A slot changes from zero to the clause violation product or x²−x, and has weight one. Raw inputs retain their value and can have weight zero or one, among other choices.
-- source:
--   Formalization of the disjoint-component candidate P06:v3:20261218T045545Z:01 (2026-12-18). The proof uses linear separation on the full polynomial space and a map into a tensor product, covering zero-weight raw variables as well.

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Field.ZMod
import Mathlib.Order.WithBot

noncomputable section
namespace DisjointIPS
open MvPolynomial

abbrev K := ZMod 2
abbrev Poly (V : Type) := MvPolynomial V K

structure System where
  Var : Type
  Input : Type
  cost : Input → ℕ
  value : Bool → Input → Poly Var
  kind : ∀ a, value false a = 0 ∨ value false a = value true a

namespace System

def subst (S : System) (b : Bool) : Poly S.Input →ₐ[K] Poly S.Var := aeval (S.value b)

def word (S : System) (l : List S.Input) : Poly S.Input := (l.map X).prod

def degree (S : System) (l : List S.Input) := (l.map S.cost).sum

def bounded (S : System) (d : ℕ) : Submodule K (Poly S.Input) :=
  Submodule.span K {p | ∃ l, S.degree l ≤ d ∧ S.word l = p}

def feasible (S : System) (d : ℕ) : Prop :=
  ∃ p : Poly S.Input, p.weightedTotalDegree S.cost ≤ d ∧
    S.subst false p = 0 ∧ S.subst true p = 1

def minimum (S : System) : WithTop ℕ := ⨅ d, ⨅ (_ : S.feasible d), (d : WithTop ℕ)

def satisfiable (S : System) : Prop :=
  ∃ x : S.Var → K, ∀ a, aeval x (S.value false a) = aeval x (S.value true a)

end System

abbrev join {ι : Type} (S : ι → System) : System where
  Var := Σ i, (S i).Var
  Input := Σ i, (S i).Input
  cost a := (S a.1).cost a.2
  value b a := rename (Sigma.mk a.1) ((S a.1).value b a.2)
  kind a := by
    rcases (S a.1).kind a.2 with h | h
    · exact .inl (by rw [h, map_zero])
    · exact .inr (by rw [h])

/-- Raw weight zero counts only generator slots; one counts all circuit inputs. -/
abbrev native {n m : ℕ} (rawWeight : ℕ) (raw : Set (Fin n))
    (gen : Fin m → Poly (Fin n)) : System where
  Var := Fin n
  Input := raw ⊕ Fin m
  cost := Sum.elim (fun _ => rawWeight) (fun _ => 1)
  value b := Sum.elim (fun i => X i.val) (fun j => if b then gen j else 0)
  kind a := by cases a with
    | inl i => exact .inr rfl
    | inr j => exact .inl rfl

structure CNF where
  n : ℕ
  m : ℕ
  clauses : Fin m → List (Fin n × Bool)
  raw : Set (Fin n)

def CNF.violation (C : CNF) (j : Fin C.m) : Poly (Fin C.n) :=
  ((C.clauses j).map fun l => if l.2 then 1 - X l.1 else X l.1).prod

def CNF.system (C : CNF) (rawWeight : ℕ) : System :=
  native rawWeight C.raw (Fin.append C.violation (fun i : Fin C.n => X i ^ 2 - X i))

def CNF.satisfied (C : CNF) : Prop :=
  ∃ x : Fin C.n → Bool, ∀ j, ∃ l ∈ C.clauses j, x l.1 = l.2

def Statement : Prop :=
  (∀ {ι : Type} [Fintype ι] (S : ι → System),
    (∀ d, (join S).feasible d ↔ ∃ i, (S i).feasible d) ∧
    (join S).minimum = (⨅ i, (S i).minimum) ∧
    (∀ i, (S i).satisfiable → (S i).minimum = ⊤)) ∧
  (∀ (C : CNF) (w : ℕ), C.satisfied → (C.system w).minimum = ⊤)

end DisjointIPS


