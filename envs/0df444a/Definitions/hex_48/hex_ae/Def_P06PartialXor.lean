-- Prove2me | Definitions.hex_48.hex_ae.Def_P06PartialXor
-- name    : P06PartialXor
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T05:56:11.214477+00:00
-- url     : https://prove2.me/theorems/48aea82e-cdce-5ee8-a1d9-d2140d23c811
-- title:
--   Finite partially selected XOR truth-table blocks over F₂
-- statement:
--   Finite nonempty-support XOR blocks with arbitrary subsets of canonical violating rows, pairwise support intersections of size at most one, the exact clause-failure and Boolean-generator source list, and the IPS certificate model with combined total degree at most one in all original and source variables before substitution, equivalent to constant source multipliers.
-- source:
--   P06-06:20261215T223533Z:01

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Fin

namespace Definitions.Def_P06PartialXor

abbrev F2 := ZMod 2
abbrev Assignment (ι : Type*) := ι → F2

def PairwiseOne {κ ι : Type*} [DecidableEq ι] (S : κ → Finset ι) : Prop :=
  ∀ b c, b ≠ c → (S b ∩ S c).card ≤ 1

structure Clause (ι : Type*) where
  support : Finset ι
  falsifyingRow : Assignment ι
  support_nonempty : support.Nonempty

structure XorBlock (ι : Type*) where
  support : Finset ι
  rhs : F2
  support_nonempty : support.Nonempty

def blockParity {ι : Type*} (b : XorBlock ι) (x : Assignment ι) : F2 :=
  ∑ i ∈ b.support, x i

def rowZeroOutsideSupport {ι : Type*} [DecidableEq ι]
    (b : XorBlock ι) (x : Assignment ι) : Prop :=
  ∀ i, i ∉ b.support → x i = 0

def canonicalRow {ι : Type*} [DecidableEq ι]
    (b : XorBlock ι) (x : Assignment ι) : Assignment ι :=
  fun i => if i ∈ b.support then x i else 0

noncomputable def violationRows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : XorBlock ι) : Finset (Assignment ι) := by
  classical
  exact Finset.univ.filter (fun x =>
    rowZeroOutsideSupport b x ∧ blockParity b x ≠ b.rhs)

def IsPartialSelection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : XorBlock ι) (selected : Finset (Assignment ι)) : Prop :=
  selected ⊆ violationRows b

def IsCompleteSelection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : XorBlock ι) (selected : Finset (Assignment ι)) : Prop :=
  selected = violationRows b

def clauseForRow {ι : Type*} (b : XorBlock ι) (row : Assignment ι) : Clause ι :=
  ⟨b.support, row, b.support_nonempty⟩

structure PartialXorSystem (ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] where
  blocks : κ → XorBlock ι
  selectedRows : κ → Finset (Assignment ι)
  selected_legal : ∀ b, IsPartialSelection (blocks b) (selectedRows b)
  pairwise_supports : PairwiseOne (fun b => (blocks b).support)

abbrev P06PartialXor (ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] := PartialXorSystem ι κ

def isCompleteBlock {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : PartialXorSystem ι κ) (b : κ) : Prop :=
  IsCompleteSelection (S.blocks b) (S.selectedRows b)

noncomputable def selectedClauseList {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : PartialXorSystem ι κ) : List (Clause ι) :=
  Finset.univ.toList.flatMap fun b =>
    (S.selectedRows b).toList.map (clauseForRow (S.blocks b))

def completeBlocksInconsistent {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : PartialXorSystem ι κ) : Prop :=
  ∀ x : Assignment ι, ∃ b, isCompleteBlock S b ∧
    blockParity (S.blocks b) x ≠ (S.blocks b).rhs

def failure {ι : Type*} (c : Clause ι) (x : Assignment ι) : F2 :=
  ∏ i ∈ c.support, if x i = c.falsifyingRow i then 1 else 0

noncomputable def clauseFactor {ι : Type*} [DecidableEq ι] (i : ι) (a : F2) :
    MvPolynomial ι F2 :=
  if a = 1 then MvPolynomial.X i else 1 - MvPolynomial.X i

noncomputable def failurePoly {ι : Type*} [DecidableEq ι] (c : Clause ι) :
    MvPolynomial ι F2 :=
  ∏ i ∈ c.support, clauseFactor i (c.falsifyingRow i)

noncomputable def booleanGenerator {ι : Type*} [DecidableEq ι] (i : ι) :
    MvPolynomial ι F2 :=
  MvPolynomial.X i ^ 2 - MvPolynomial.X i

def sourceDegree {ι : Type*} [DecidableEq ι] (p : MvPolynomial ι F2) :=
  MvPolynomial.totalDegree p

def SelectedClauses (ι : Type*) := List (Clause ι)

def sourceValue {ι : Type*} (cs : SelectedClauses ι) (x : Assignment ι) : List F2 :=
  cs.map (fun c => failure c x)

noncomputable def ipsSources {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cs : SelectedClauses ι) : List (MvPolynomial ι F2) :=
  cs.map failurePoly ++ (Finset.univ.toList.map booleanGenerator)

noncomputable def sourceLinearCombination {ι : Type*}
    (sources : List (MvPolynomial ι F2))
    (coeff : Fin sources.length → F2) : MvPolynomial ι F2 :=
  ∑ j : Fin sources.length, MvPolynomial.C (coeff j) * sources.get j

def appendFinEquiv {α : Type*} (p q : List α) :
    Fin (p.length + q.length) ≃ Fin (p ++ q).length where
  toFun := Fin.cast List.length_append.symm
  invFun := Fin.cast List.length_append
  left_inv := by
    intro i
    apply Fin.ext
    simp
  right_inv := by
    intro i
    apply Fin.ext
    simp

/-- Substitute the original variables by their formal polynomial variables and
all source variables by zero. -/
noncomputable def ipsVariablesAtZero {ι : Type*} (sources : List (MvPolynomial ι F2)) :
    (ι ⊕ Fin sources.length) → MvPolynomial ι F2
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr _ => 0

/-- Substitute the original variables by themselves and source variables by
the corresponding source polynomials. -/
noncomputable def ipsVariablesAtSources {ι : Type*} (sources : List (MvPolynomial ι F2)) :
    (ι ⊕ Fin sources.length) → MvPolynomial ι F2
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr j => sources.get j

/-- The full degree-one IPS semantics: one polynomial in the original and
source variables, of total degree at most one, vanishing at `Y = 0` and
evaluating to one at the source polynomials. -/
def HasDegreeOneSourceZeroRefutation {ι : Type*}
    (sources : List (MvPolynomial ι F2)) : Prop :=
  ∃ p : MvPolynomial (ι ⊕ Fin sources.length) F2,
    p.totalDegree ≤ 1 ∧
    MvPolynomial.eval₂ MvPolynomial.C (ipsVariablesAtZero sources) p = 0 ∧
    MvPolynomial.eval₂ MvPolynomial.C (ipsVariablesAtSources sources) p = 1

/-- The equivalent occurrence-indexed constant-multiplier form. -/
def HasConstantSourceCombination {ι : Type*}
    (sources : List (MvPolynomial ι F2)) : Prop :=
  ∃ coeff : Fin sources.length → F2,
    sourceLinearCombination sources coeff = 1

end Definitions.Def_P06PartialXor


