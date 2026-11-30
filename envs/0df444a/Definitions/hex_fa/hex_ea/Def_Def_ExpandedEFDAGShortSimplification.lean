-- Prove2me | Definitions.hex_fa.hex_ea.Def_Def_ExpandedEFDAGShortSimplification
-- name    : Def_ExpandedEFDAGShortSimplification
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:06:44.770401+00:00
-- url     : https://prove2.me/theorems/faea2d74-46f8-5f54-9657-50a56eec3cb0
-- title:
--   Extension chain, literal expansion, and a fixed Hilbert-Frege proof encoding
-- statement:
--   Uses an explicit syntax of implication and negation, defines conjunction, disjunction and biconditional, allocates disjoint variable indices for x, z, u, v, constructs the fully expanded and left-associated formulas, and counts occurrences. Proof lines are actual instances of a fixed complete Hilbert-Frege axiom basis, the stated extension premises, or modus ponens from earlier lines; proofBits charges formulas and line references. The claimed proof and asymptotic bound are not supplied.
-- source:
--   P07:306–307; P07:v2:20261128T173030Z:01, fixed source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic

namespace ExpandedEFDAGShortSimplification

inductive Formula where
  | var (index : Nat)
  | neg (a : Formula)
  | imp (a b : Formula)
  deriving DecidableEq, Repr

def conj (a b : Formula) : Formula := .neg (.imp a (.neg b))
def disj (a b : Formula) : Formula := .imp (.neg a) b
def iff (a b : Formula) : Formula := conj (.imp a b) (.imp b a)

def x : Formula := .var 0
def u (i : Nat) : Formula := .var (3 * i + 2)
def v (i : Nat) : Formula := .var (3 * i + 3)
def z : Nat → Formula
  | 0 => x
  | i + 1 => .var (3 * i + 1)

def extension (i : Nat) : Formula :=
  iff (z (i + 1)) (disj (conj (z i) (u i)) (conj (z i) (v i)))

def fullyExpanded : Nat → Formula
  | 0 => x
  | i + 1 => disj (conj (fullyExpanded i) (u i))
      (conj (fullyExpanded i) (v i))

def simplified : Nat → Formula
  | 0 => x
  | i + 1 => conj (simplified i) (disj (u i) (v i))

def occurrences (target : Nat) : Formula → Nat
  | .var i => if i = target then 1 else 0
  | .neg a => occurrences target a
  | .imp a b => occurrences target a + occurrences target b

/-- A fixed complete Hilbert-Frege basis for implication and negation. -/
def Axiom (f : Formula) : Prop :=
  (∃ a b, f = .imp a (.imp b a)) ∨
  (∃ a b c, f = .imp (.imp a (.imp b c))
    (.imp (.imp a b) (.imp a c))) ∨
  (∃ a b, f = .imp (.imp (.neg b) (.neg a)) (.imp a b))

/-- Every line is an axiom instance, one of the extension definitions, or follows
by modus ponens from two earlier lines. No expanded definition is taken as an axiom. -/
def IsProof (premises proof : List Formula) : Prop :=
  ∀ i : Fin proof.length,
    Axiom (proof.get i) ∨ proof.get i ∈ premises ∨
      ∃ j k : Fin proof.length,
        j.val < i.val ∧ k.val < i.val ∧
          proof.get k = .imp (proof.get j) (proof.get i)

/-- A self-delimiting binary-variable cost and two bits per formula constructor. -/
def formulaBits : Formula → Nat
  | .var i => 3 + 2 * (Nat.log2 (i + 1) + 1)
  | .neg a => 2 + formulaBits a
  | .imp a b => 2 + formulaBits a + formulaBits b

/-- Charge each proof line's formula and binary references to earlier lines. -/
def proofBits (proof : List Formula) : Nat :=
  proof.foldl (fun bits f => bits + formulaBits f) 0 +
    10 * proof.length * (Nat.log2 (proof.length + 1) + 1)

def FullClaim : Prop :=
  (∀ i, occurrences 0 (fullyExpanded i) = 2 ^ i) ∧
  ∃ c : Nat, ∀ n : Nat,
    ∃ proof : List Formula,
      IsProof ((List.range n).map extension) proof ∧
      (∀ i : Fin (n + 1), 0 < i.val →
        iff (z i.val) (simplified i.val) ∈ proof) ∧
      proofBits proof ≤ c * (n + 1) ^ 2 * (Nat.log2 (n + 2) + 1)

end ExpandedEFDAGShortSimplification


