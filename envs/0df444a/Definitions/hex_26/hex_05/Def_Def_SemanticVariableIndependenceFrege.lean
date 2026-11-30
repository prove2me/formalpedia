-- Prove2me | Definitions.hex_26.hex_05.Def_Def_SemanticVariableIndependenceFrege
-- name    : Def_SemanticVariableIndependenceFrege
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:10:34.486722+00:00
-- url     : https://prove2.me/theorems/26055591-9da1-5670-a9db-0b39f3848fa8
-- title:
--   Boolean semantic independence and a fixed Frege proof system
-- statement:
--   Defines actual Boolean evaluation and independence by comparing assignments x=0 and x=1; the false constant is represented by ¬(p→p) in the implication-negation language. The fixed Frege basis has explicit axiom schemes and earlier-line modus ponens. The premise and conclusion each quantify a uniform polynomial exponent and charge actual formulas and proof-line references. This is a candidate implication; no proof is supplied.
-- source:
--   P07:310, event P07:v2:20261129T032030Z:01, fixed source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic

namespace SemanticVariableIndependenceFrege

inductive Formula where
  | var (index : Nat)
  | neg (a : Formula)
  | imp (a b : Formula)
  deriving DecidableEq, Repr

def conj (a b : Formula) : Formula := .neg (.imp a (.neg b))
def iff (a b : Formula) : Formula := conj (.imp a b) (.imp b a)

def evaluate (assignment : Nat → Bool) : Formula → Bool
  | .var i => assignment i
  | .neg a => !(evaluate assignment a)
  | .imp a b => !(evaluate assignment a) || evaluate assignment b

def Tautology (f : Formula) : Prop :=
  ∀ assignment, evaluate assignment f = true

def Independent (f : Formula) (x : Nat) : Prop :=
  ∀ assignment : Nat → Bool,
    evaluate (Function.update assignment x false) f =
      evaluate (Function.update assignment x true) f

/-- A uniformly false formula in the implication/negation language. -/
def falseFormula : Formula := .neg (.imp (.var 0) (.var 0))

def fixFalse (x : Nat) : Formula → Formula
  | .var i => if i = x then falseFormula else .var i
  | .neg a => .neg (fixFalse x a)
  | .imp a b => .imp (fixFalse x a) (fixFalse x b)

def Axiom (f : Formula) : Prop :=
  (∃ a b, f = .imp a (.imp b a)) ∨
  (∃ a b c, f = .imp (.imp a (.imp b c))
    (.imp (.imp a b) (.imp a c))) ∨
  (∃ a b, f = .imp (.imp (.neg b) (.neg a)) (.imp a b))

def IsProof (proof : List Formula) : Prop :=
  ∀ i : Fin proof.length,
    Axiom (proof.get i) ∨
      ∃ j k : Fin proof.length,
        j.val < i.val ∧ k.val < i.val ∧
          proof.get k = .imp (proof.get j) (proof.get i)

def formulaBits : Formula → Nat
  | .var i => 3 + 2 * (Nat.log2 (i + 1) + 1)
  | .neg a => 2 + formulaBits a
  | .imp a b => 2 + formulaBits a + formulaBits b

def proofBits (proof : List Formula) : Nat :=
  proof.foldl (fun bits f => bits + formulaBits f) 0 +
    10 * proof.length * (Nat.log2 (proof.length + 1) + 1)

def ShortIndependentFixing : Prop :=
  ∃ a : Nat, ∀ (f : Formula) (x : Nat), Independent f x →
    ∃ proof : List Formula,
      IsProof proof ∧ iff f (fixFalse x f) ∈ proof ∧
      proofBits proof ≤ (formulaBits f + Nat.log2 (x + 1) + 2) ^ a

def FregePolynomiallyBounded : Prop :=
  ∃ c : Nat, ∀ f : Formula, Tautology f →
    ∃ proof : List Formula,
      IsProof proof ∧ f ∈ proof ∧ proofBits proof ≤ (formulaBits f + 2) ^ c

def FullClaim : Prop := ShortIndependentFixing → FregePolynomiallyBounded

end SemanticVariableIndependenceFrege


