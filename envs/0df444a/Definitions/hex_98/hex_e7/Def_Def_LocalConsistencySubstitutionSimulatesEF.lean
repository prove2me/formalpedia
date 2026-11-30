-- Prove2me | Definitions.hex_98.hex_e7.Def_Def_LocalConsistencySubstitutionSimulatesEF
-- name    : Def_LocalConsistencySubstitutionSimulatesEF
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:08:53.158467+00:00
-- url     : https://prove2.me/theorems/98e71774-4efb-5221-9e6b-946f2fefd244
-- title:
--   Acyclic extension-Frege proofs and ordinary Frege consistency proofs
-- statement:
--   Explicitly defines the fixed Frege axiom schemes and modus ponens, formula syntax, fresh acyclic extension premises, admissible original-variable conclusion, capture-free simultaneous formula substitution, proof bit-size, all original-variable replacement formulas, each actual local Frege proof, and the uniform instance-independent polynomial conclusion. The proof of this simulation is not supplied.
-- source:
--   P07:309, event P07:v2:20261129T022030Z:01, fixed source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic

namespace LocalConsistencySubstitutionSimulatesEF

inductive Formula where
  | var (index : Nat)
  | neg (a : Formula)
  | imp (a b : Formula)
  deriving DecidableEq, Repr

def conj (a b : Formula) : Formula := .neg (.imp a (.neg b))
def iff (a b : Formula) : Formula := conj (.imp a b) (.imp b a)

def occurrences (target : Nat) : Formula → Nat
  | .var i => if i = target then 1 else 0
  | .neg a => occurrences target a
  | .imp a b => occurrences target a + occurrences target b

def VarsBelow (bound : Nat) (f : Formula) : Prop :=
  ∀ i, 0 < occurrences i f → i < bound

def Axiom (f : Formula) : Prop :=
  (∃ a b, f = .imp a (.imp b a)) ∨
  (∃ a b c, f = .imp (.imp a (.imp b c))
    (.imp (.imp a b) (.imp a c))) ∨
  (∃ a b, f = .imp (.imp (.neg b) (.neg a)) (.imp a b))

def IsProof (premises proof : List Formula) : Prop :=
  ∀ i : Fin proof.length,
    Axiom (proof.get i) ∨ proof.get i ∈ premises ∨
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

def extensionPremises (m : Nat) (definitions : List Formula) : List Formula :=
  (List.finRange definitions.length).map
    (fun i => iff (.var (m + i.val)) (definitions.get i))

def substitute (m : Nat) (replacements : List Formula) : Formula → Formula
  | .var i => if i < m then .var i else (replacements[i - m]?).getD (.var i)
  | .neg a => .neg (substitute m replacements a)
  | .imp a b => .imp (substitute m replacements a) (substitute m replacements b)

def EFCertificate (m N : Nat) (definitions proof : List Formula) (goal : Formula) : Prop :=
  (∀ i : Fin definitions.length, VarsBelow (m + i.val) (definitions.get i)) ∧
  (∀ f ∈ proof, VarsBelow (m + definitions.length) f) ∧
  VarsBelow m goal ∧ goal ∈ proof ∧
  IsProof (extensionPremises m definitions) proof ∧
  proofBits proof +
    definitions.foldl (fun bits f => bits + formulaBits f) 0 + formulaBits goal ≤ N

def LocalConsistency (m N a : Nat) (definitions replacements : List Formula) : Prop :=
  replacements.length = definitions.length ∧
  ∀ i : Fin definitions.length,
    ∃ h : i.val < replacements.length,
      VarsBelow m (replacements.get ⟨i.val, h⟩) ∧
      formulaBits (replacements.get ⟨i.val, h⟩) ≤ N ^ a ∧
      ∃ proof : List Formula,
        IsProof [] proof ∧
        iff (replacements.get ⟨i.val, h⟩)
          (substitute m replacements (definitions.get i)) ∈ proof ∧
        proofBits proof ≤ N ^ a

/-- The simulation's polynomial exponent is uniform over all instances, but may
    depend on the exponent bounding the supplied local consistency proofs. -/
def FullClaim : Prop :=
  ∀ a : Nat, ∃ c : Nat, ∀ (m N : Nat) (definitions replacements proof : List Formula)
      (goal : Formula),
    2 ≤ N → EFCertificate m N definitions proof goal →
    LocalConsistency m N a definitions replacements →
    ∃ ordinary : List Formula,
      IsProof [] ordinary ∧ goal ∈ ordinary ∧ proofBits ordinary ≤ N ^ c

end LocalConsistencySubstitutionSimulatesEF


