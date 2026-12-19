-- Prove2me | Definitions.hex_ce.hex_ae.Def_ReversiblePinsDegreeOneIff
-- name    : ReversiblePinsDegreeOneIff
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-19T00:29:33.250016+00:00
-- url     : https://prove2.me/theorems/ceae83eb-ebe2-52e9-91ae-17d01024ad12
-- title:
--   Finite implication systems and degree-one IPS
-- statement:
--   Native F₂ implication, signed pin, and Boolean-defect source slots with reversible connectivity and the exact degree-one certificate criterion.
-- source:
--   /tmp/p13-remote-scan-sh4h0tzk/fresh18/campaign-04-06.txt:486-510

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

noncomputable section
namespace ReversiblePins
open MvPolynomial

abbrev K := ZMod 2
abbrev Poly (V : Type) := MvPolynomial V K

variable {V : Type}

def implication (u v : V) : Poly V := X u * (1 + X v)
def positivePin (u : V) : Poly V := 1 + X u
def negativePin (u : V) : Poly V := X u
def booleanSlot (u : V) : Poly V := X u ^ 2 + X u

def ReversibleStep (E : Finset (V × V)) (u v : V) : Prop :=
  (u, v) ∈ E ∧ (v, u) ∈ E

def ReversibleConnected (E : Finset (V × V)) : V → V → Prop :=
  Relation.EqvGen (ReversibleStep E)

def DegreeOneIPS [Fintype V] (E : Finset (V × V)) (Pos Neg : Finset V) : Prop :=
  ∃ (ce : V × V → K) (cp : V → K) (cn : V → K) (cb : V → K),
    (∑ e ∈ E, C (ce e) * implication e.1 e.2) +
    (∑ u ∈ Pos, C (cp u) * positivePin u) +
    (∑ u ∈ Neg, C (cn u) * negativePin u) +
    (∑ u ∈ (Finset.univ : Finset V), C (cb u) * booleanSlot u) = 1

def OppositePinsReversiblyConnected (E : Finset (V × V)) (Pos Neg : Finset V) : Prop :=
  ∃ p ∈ Pos, ∃ n ∈ Neg, ReversibleConnected E p n

def GlobalCriterion [Fintype V] (E : Finset (V × V)) (Pos Neg : Finset V) : Prop :=
  DegreeOneIPS E Pos Neg ↔ OppositePinsReversiblyConnected E Pos Neg

end ReversiblePins


