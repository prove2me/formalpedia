-- Prove2me | Definitions.hex_93.hex_94.Def_MUT_TestResources
-- name    : MUT_TestResources
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:19:05.102112+00:00
-- url     : https://prove2.me/theorems/9394222e-b7c0-5018-ad1e-d83839f163a7
-- title:
--   Binary encodings and finite-alphabet computation resources
-- statement:
--   Natural numbers use binary digits with a unary length prefix. Polynomial time and polynomial space are defined using the library's finite multitape machines, with every stack alphabet required to be finite; polynomial space bounds all reachable configurations. Reductions are polynomial-time transformations of binary words, and PSPACE-completeness includes both membership and reductions from every polynomial-space language.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicitly specified model for the remaining questions, 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU A05: bit costs are explicit; no unit-cost real arithmetic or oracle-machine resource claim.

import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
noncomputable section
namespace MindUploadingTheory

def testNatCode (n : ℕ) : List Bool :=
  List.replicate (Computability.encodeNat n).length true ++ [false] ++
    Computability.encodeNat n
def testNatListCode (xs : List ℕ) : List Bool :=
  testNatCode xs.length ++ xs.flatMap testNatCode
def testBoolListCode (xs : List Bool) : List Bool :=
  testNatCode xs.length ++ xs

abbrev TestLanguage := List Bool → Prop
def testMachineSpace (M : Turing.FinTM2) (c : M.Cfg) : ℕ :=
  letI : Fintype M.K := M.kFin
  ∑ k : M.K, (c.stk k).length

def TestPolynomialTime (L : TestLanguage) : Prop :=
  ∃ f : List Bool → Bool,
    (∃ M : Turing.TM2ComputableInPolyTime
      (fun w : List Bool => w) (fun b : Bool => [b]) f,
      ∀ k : M.tm.K, Finite (M.tm.Γ k)) ∧
    ∀ w, f w = true ↔ L w

def TestPolynomialSpace (L : TestLanguage) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
    (∀ k : M.tm.K, Finite (M.tm.Γ k)) ∧
    ∀ w : List Bool, ∃ b : Bool,
      (b = true ↔ L w) ∧
      Nonempty (Turing.TM2Outputs M.tm (w.map M.inputAlphabet.invFun)
        (some ([b].map M.outputAlphabet.invFun))) ∧
      ∀ c : M.tm.Cfg,
        Relation.ReflTransGen
          (fun a b : M.tm.Cfg => M.tm.step a = some b)
          (Turing.initList M.tm (w.map M.inputAlphabet.invFun)) c →
        testMachineSpace M.tm c ≤ p.eval w.length

def TestPolyReduction (L₁ L₂ : TestLanguage) : Prop :=
  ∃ f : List Bool → List Bool,
    (∃ M : Turing.TM2ComputableInPolyTime
      (fun w : List Bool => w) (fun w : List Bool => w) f,
      ∀ k : M.tm.K, Finite (M.tm.Γ k)) ∧
    ∀ w, L₁ w ↔ L₂ (f w)

def TestPSpaceComplete (L : TestLanguage) : Prop :=
  TestPolynomialSpace L ∧
    ∀ A : TestLanguage, TestPolynomialSpace A → TestPolyReduction A L

end MindUploadingTheory


