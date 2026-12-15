-- Prove2me | Definitions.hex_67.hex_db.Def_P06CnfExactCover
-- name    : P06CnfExactCover
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T01:20:50.491393+00:00
-- url     : https://prove2.me/theorems/67dbf29f-abaa-5169-bd78-8244c34c0265
-- title:
--   An explicit unsatisfiable CNF and its full IPS certificate encoding
-- statement:
--   The explicit F2 CNF encoding, numbering of clause and Boolean sources, and the ordinary IPS certificate predicate with a bound on total degree in formula variables and source placeholders, for indexed families of 3-element sets.
-- source:
--   P06 campaign chair event 2026-12-10 15:15:45 UTC, fixed GitLab archive revision bb4c0848838f3cf0f379cce05b86de734fa89cce; independently reconstructed Lean proof.

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MonoidAlgebra.Degree
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Fin.Basic

/-! Source-derived model for the explicit CNF and its IPS certificates. -/
noncomputable section

namespace TwelveSeats.IPSCnfEncoding
open scoped BigOperators

abbrev Literal := ℕ × Bool

abbrev Clause := List Literal

abbrev CNF := List Clause

abbrev F := ZMod 2

abbrev P := MvPolynomial ℕ F

def repeats (q : ℕ) := 2*(q+2)+1

def blockWidth (q : ℕ) := 3*q+1

def chainLength (q : ℕ) := 1 + repeats q * blockWidth q

def node (q block slot : ℕ) : ℕ := 1 + block * blockWidth q + slot

def chainClause (i : ℕ) : Clause :=
  (List.range i).map (fun j => (j, false)) ++ [(i, true)]

def guardClause (q : ℕ) : Clause := [(chainLength q, false)]

def markerClause (q : ℕ) : Clause :=
  (chainLength q, true) :: (List.range (repeats q)).map (fun b => (node q b 0, false))

def tripleClause (q : ℕ) (u : Fin 3 → Fin (3*q)) : Clause :=
  (chainLength q, true) :: (List.range (repeats q)).flatMap
    (fun b => (List.finRange 3).map (fun k => (node q b (u k).val.succ, false)))

def encode (q m : ℕ) (triples : Fin m → Fin 3 → Fin (3*q)) : CNF :=
  (List.range (chainLength q)).map chainClause ++ [guardClause q, markerClause q] ++
    (List.finRange m).map (fun t => tripleClause q (triples t))

noncomputable def literalViolation (l : Literal) : P :=
  if l.2 then 1 + MvPolynomial.X l.1 else MvPolynomial.X l.1

noncomputable def clauseViolation (c : Clause) : P := (c.map literalViolation).prod

end TwelveSeats.IPSCnfEncoding

namespace TwelveSeats.IPSFactorization
open scoped BigOperators
variable {X Y T I : Type*}
variable [Fintype X] [Fintype Y] [Fintype T] [Fintype I]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq T] [DecidableEq I]

abbrev V (X Y T : Type*) := (X ⊕ Y) ⊕ Option (Option T)

end TwelveSeats.IPSFactorization

namespace TwelveSeats.IPSGroupedCertificate
open scoped BigOperators
variable {C T X : Type*} [Fintype C] [DecidableEq C] [DecidableEq T]

abbrev F := ZMod 2

abbrev P (α : Type*) := MvPolynomial α F

abbrev Slot (C T : Type*) := C ⊕ Option T

end TwelveSeats.IPSGroupedCertificate

namespace X3CCountingAux
open scoped BigOperators
variable {U T : Type*} [Fintype U] [Fintype T] [DecidableEq U]

/-- The explicit family of indexed triples has an exact cover. -/
def HasExactCover (sets : T → Finset U) : Prop :=
  ∃ chosen : Finset T, ∀ u : U, (chosen.filter fun t => u ∈ sets t).card = 1

end X3CCountingAux

namespace TwelveSeats.IPSTransitiveChain
open scoped BigOperators
open TwelveSeats.IPSGroupedCertificate
variable {X : Type*}

def chainPrefix (node : ℕ → P X) (i : ℕ) : P X := ∏ j ∈ Finset.range i, node j

def clause (node : ℕ → P X) (i : ℕ) : P X := chainPrefix node i * (1 + node i)

def chainSourceImages {n : ℕ} {T : Type*}
    (node : ℕ → P X) (guard : P X) (sinks : T → P X) :
    Slot (Fin n) T → P X
  | .inl i => clause node i.val
  | .inr none => guard
  | .inr (some t) => sinks t

end TwelveSeats.IPSTransitiveChain

namespace TwelveSeats.IPSCoverUpper
open scoped BigOperators
open TwelveSeats.IPSGroupedCertificate TwelveSeats.IPSTransitiveChain
variable {U T : Type*} [Fintype U] [DecidableEq U] [DecidableEq T]

abbrev N (U : Type*) [Fintype U] := Fintype.card U + 1

abbrev V (U : Type*) := Option U ⊕ PUnit

def node (order : Fin (N U) ≃ Option U) (i : ℕ) : P (V U) :=
  if h : i < N U then MvPolynomial.X (.inl (order ⟨i, h⟩)) else 1

def guard : P (V U) := MvPolynomial.X (.inr PUnit.unit)

def sink (sets : T → Finset U) (t : T) : P (V U) :=
  (1 + guard) * ∏ u ∈ sets t, MvPolynomial.X (.inl (some u))

def actualImages (sets : T → Finset U) (order : Fin (N U) ≃ Option U) :
    Slot (Fin (N U)) T → P (V U) :=
  chainSourceImages (node order) guard (sink sets)

end TwelveSeats.IPSCoverUpper

namespace TwelveSeats.IPSRepeatedUpper
open scoped BigOperators
open TwelveSeats.IPSGroupedCertificate TwelveSeats.IPSCoverUpper
variable {U T : Type} [Fintype U] [DecidableEq U] [DecidableEq T]

def repeatedSets (r : ℕ) (sets : T → Finset U) : Option T → Finset (Fin r × Option U)
  | none => Finset.univ.filter (fun p => p.2 = none)
  | some t => Finset.univ.filter (fun p => ∃ u ∈ sets t, p.2 = some u)

end TwelveSeats.IPSRepeatedUpper

namespace TwelveSeats.IPSCnfOrder
open scoped BigOperators
open TwelveSeats.IPSGroupedCertificate TwelveSeats.IPSCoverUpper
open TwelveSeats.IPSRepeatedUpper
variable {U : Type} [Fintype U]

def optionAsSum (α : Type) : Option α ≃ (PUnit : Type) ⊕ α where
  toFun
    | none => .inl PUnit.unit
    | some a => .inr a
  invFun
    | .inl _ => none
    | .inr a => some a
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x with | inl u => cases u; rfl | inr a => rfl

def unitAsFin : (PUnit : Type) ≃ Fin 1 where
  toFun _ := 0
  invFun _ := PUnit.unit
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; apply Fin.ext; have := x.isLt; omega

/-- Index zero is the marker; index i+1 is the original element i. -/
def markerFirstIndex (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) where
  toFun := Fin.cases none some
  invFun := fun x => match x with | none => 0 | some i => i.succ
  left_inv := by
    intro i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      rfl
  right_inv := by
    intro x
    cases x <;> rfl

def encodeOrder (r : ℕ) (index : Fin (Fintype.card U + 1) ≃ Option U) :
    Option (Fin r × Option U) ≃ Fin (1 + r * (Fintype.card U + 1)) :=
  (optionAsSum _).trans
    ((Equiv.sumCongr unitAsFin (Equiv.prodCongr (Equiv.refl _) index.symm)).trans
      ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv))

def repeatedOrder (r : ℕ) (index : Fin (Fintype.card U + 1) ≃ Option U) :
    Fin (N (Fin r × Option U)) ≃ Option (Fin r × Option U) :=
  (finCongr (by simp [N, Nat.add_comm])).trans (encodeOrder r index).symm

/-- Number the actual chain variables first and place the sink last. -/
def variableNumbering (r : ℕ) (index : Fin (Fintype.card U + 1) ≃ Option U) :
    V (Fin r × Option U) ≃ Fin (N (Fin r × Option U) + 1) :=
  (Equiv.sumCongr (repeatedOrder r index).symm unitAsFin).trans finSumFinEquiv

end TwelveSeats.IPSCnfOrder

namespace TwelveSeats.IPSCnfBridge
open scoped BigOperators
open TwelveSeats.IPSGroupedCertificate TwelveSeats.IPSCoverUpper
open TwelveSeats.IPSTransitiveChain TwelveSeats.IPSRepeatedUpper TwelveSeats.IPSCnfOrder
open TwelveSeats.IPSCnfEncoding

abbrev U (q : ℕ) := Fin (3*q)

abbrev W (q : ℕ) := Fin (repeats q) × Option (U q)

def finiteMarkerIndex (n : ℕ) :
    Fin (Fintype.card (Fin n) + 1) ≃ Option (Fin n) :=
  (finCongr (by simp)).trans (markerFirstIndex n)

noncomputable def renameVariables (q : ℕ) :
    P (V (W q)) →ₐ[ZMod 2] MvPolynomial ℕ (ZMod 2) :=
  MvPolynomial.rename (fun v => (variableNumbering (repeats q) (finiteMarkerIndex (3*q)) v).val)

end TwelveSeats.IPSCnfBridge

namespace TwelveSeats.IPSCnfUnsat
open scoped BigOperators
open TwelveSeats.IPSCnfEncoding TwelveSeats.IPSCnfBridge

def LiteralHolds (a : ℕ → F) (l : Literal) : Prop :=
  if l.2 then a l.1 = 1 else a l.1 = 0

end TwelveSeats.IPSCnfUnsat

namespace TwelveSeats.IPSCnfUpper
open scoped BigOperators
open TwelveSeats.IPSGroupedCertificate TwelveSeats.IPSCoverUpper
open TwelveSeats.IPSTransitiveChain TwelveSeats.IPSRepeatedUpper
open TwelveSeats.IPSCnfOrder TwelveSeats.IPSCnfEncoding TwelveSeats.IPSCnfBridge

def tripleSets {q m : ℕ} (triples : Fin m → Fin 3 → U q) : Fin m → Finset (U q) :=
  fun t => Finset.univ.image (triples t)

def slotClause {q m : ℕ} (triples : Fin m → Fin 3 → U q) :
    Slot (Fin (N (W q))) (Option (Fin m)) → Clause
  | .inl i => chainClause i.val
  | .inr none => guardClause q
  | .inr (some none) => markerClause q
  | .inr (some (some t)) => tripleClause q (triples t)

def allSlots (q m : ℕ) : List (Slot (Fin (N (W q))) (Option (Fin m))) :=
  (List.finRange (N (W q))).map Sum.inl ++
    [Sum.inr none, Sum.inr (some none)] ++
    (List.finRange m).map (fun t => Sum.inr (some (some t)))

end TwelveSeats.IPSCnfUpper

namespace TwelveSeats.IPSFullCertificate
open scoped BigOperators
open TwelveSeats.IPSGroupedCertificate TwelveSeats.IPSCoverUpper
open TwelveSeats.IPSTransitiveChain TwelveSeats.IPSRepeatedUpper
open TwelveSeats.IPSCnfOrder TwelveSeats.IPSCnfEncoding TwelveSeats.IPSCnfUpper
open TwelveSeats.IPSCnfBridge

abbrev F := ZMod 2

abbrev P (α : Type*) := MvPolynomial α F

abbrev InputVar (q : ℕ) : Type := Option (W q)

abbrev BaseVar (q : ℕ) : Type := V (W q)

abbrev LocalSource (q : ℕ) : Type := Fin (N (W q)) ⊕ BaseVar q

abbrev Rule (m : ℕ) : Type := Option (Fin m)

abbrev FullVar (q m : ℕ) : Type := TwelveSeats.IPSFactorization.V (InputVar q) (LocalSource q) (Rule m)

def actualFullImages {q m : ℕ} (triples : Fin m → Fin 3 → U q) :
    FullVar q m → P (BaseVar q)
  | .inl (.inl x) => MvPolynomial.X (.inl x)
  | .inl (.inr (.inl i)) =>
      actualImages (repeatedSets (repeats q) (tripleSets triples))
        (repeatedOrder (repeats q) (finiteMarkerIndex (3*q))) (.inl i)
  | .inl (.inr (.inr x)) => MvPolynomial.X x ^ 2 + MvPolynomial.X x
  | .inr none => MvPolynomial.X (.inr PUnit.unit)
  | .inr (some none) =>
      actualImages (repeatedSets (repeats q) (tripleSets triples))
        (repeatedOrder (repeats q) (finiteMarkerIndex (3*q))) (.inr none)
  | .inr (some (some t)) =>
      actualImages (repeatedSets (repeats q) (tripleSets triples))
        (repeatedOrder (repeats q) (finiteMarkerIndex (3*q))) (.inr (some t))

def weakFullImages {q m : ℕ} : FullVar q m → P (BaseVar q)
  | .inl (.inl x) => MvPolynomial.X (.inl x)
  | .inr none => MvPolynomial.X (.inr PUnit.unit)
  | _ => 0

def sourceEmbedding {q m : ℕ} : Slot (Fin (N (W q))) (Rule m) → FullVar q m
  | .inl i => .inl (.inr (.inl i))
  | .inr none => .inr (some none)
  | .inr (some t) => .inr (some (some t))

end TwelveSeats.IPSFullCertificate

namespace TwelveSeats.IPSNumberedCertificate
open scoped BigOperators
open TwelveSeats.IPSGroupedCertificate TwelveSeats.IPSCoverUpper
open TwelveSeats.IPSCnfOrder TwelveSeats.IPSCnfEncoding TwelveSeats.IPSCnfBridge
open TwelveSeats.IPSCnfUpper TwelveSeats.IPSFullCertificate

abbrev F := ZMod 2

abbrev P (α : Type*) := MvPolynomial α F

def number (q : ℕ) (x : BaseVar q) : ℕ :=
  (variableNumbering (repeats q) (finiteMarkerIndex (3*q)) x).val

def numberedFullImages {q m : ℕ} (triples : Fin m → Fin 3 → U q)
    (v : FullVar q m) : P ℕ := renameVariables q (actualFullImages triples v)

def numberedWeakImages {q m : ℕ} (v : FullVar q m) : P ℕ :=
  renameVariables q (weakFullImages v)

def HasNumberedCertificate {q m : ℕ} (triples : Fin m → Fin 3 → U q) : Prop :=
  ∃ p : P (FullVar q m), p.totalDegree ≤ q + 2 ∧
    MvPolynomial.aeval numberedWeakImages p = 0 ∧
    MvPolynomial.aeval (numberedFullImages triples) p = 1

end TwelveSeats.IPSNumberedCertificate

end


