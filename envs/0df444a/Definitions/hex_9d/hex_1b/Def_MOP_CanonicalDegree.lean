-- Prove2me | Definitions.hex_9d.hex_1b.Def_MOP_CanonicalDegree
-- name    : MOP_CanonicalDegree
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:17:15.612081+00:00
-- url     : https://prove2.me/theorems/9d1b7751-9374-5fa2-9dc3-0d37c3e582c0
-- title:
--   Canonical form of the neural ideal and polynomial-time decision from an input table
-- statement:
--   This defines the neural ideal over the two-element field, minimal pseudo-monomials with no removable factor, and a degree bound for all minimal pseudo-monomials. It also defines the conventions that the empty word is present, every neuron occurs, and occurrence columns are distinct, together with an input table listing all bits and polynomial-time decision by a finite stack machine in terms of total input length.
-- source:
--   Ryan Curry, R. Amzi Jeffs, Nora Youngs, and Ziyu Zhao, Recognizing and Realizing Inductively Pierced Codes, Journal of Computational Geometry 14(1), 174-194 (2023), https://doi.org/10.20382/jocg.v14i1a7 ; published full text https://jocg.org/index.php/jocg/article/download/3956/3369 . Definition 4 and Conventions (1)-(3), printed pp.177-178; Conjecture 26 and the paragraph immediately following it, printed p.191 (PDF page 18). Preprint arXiv:2207.06266v1 calls this Conjecture 25. Carina Curto, Vladimir Itskov, Alan Veliz-Cuba, and Nora Youngs, The Neural Ring: An Algebraic Tool for Analyzing the Intrinsic Structure of Neural Codes, Bulletin of Mathematical Biology 75(9), 1571-1611 (2013), arXiv:1212.4201v2, https://arxiv.org/html/1212.4201v2 . Sections 3.4 and 4.3. The explicit framed binary-table encoding fixes the input convention: length n+1+m(n+1), polynomially equivalent to nm on nonzero n and codes satisfying the source conventions. The machine and time polynomial may depend on fixed d, but not on n or the input code.

import Definitions.hex_4f.hex_34.Def_MOP_ConvexCodes
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.List.OfFn

noncomputable section

open scoped BigOperators

namespace MindUploadOpen.CanonicalDegree

open MindUploadOpen.ConvexCodes

abbrev NeuralPolynomial (n : ℕ) := MvPolynomial (Fin n) (ZMod 2)

def pseudo {n : ℕ} (s t : Finset (Fin n)) : NeuralPolynomial n :=
  (∏ i ∈ s, MvPolynomial.X i) * (∏ j ∈ t, (1 - MvPolynomial.X j))

def neuralIdeal {n : ℕ} (C : Code n) : Ideal (NeuralPolynomial n) :=
  Ideal.span {f | ∃ c : Finset (Fin n), c ∉ C ∧ f = pseudo c (Finset.univ \ c)}

def CanonicalPair {n : ℕ} (C : Code n) (s t : Finset (Fin n)) : Prop :=
  Disjoint s t ∧ pseudo s t ∈ neuralIdeal C ∧
    ∀ s' t' : Finset (Fin n), s' ⊆ s → t' ⊆ t →
      pseudo s' t' ∈ neuralIdeal C → s' = s ∧ t' = t

def DegreeAtMost {n : ℕ} (C : Code n) (d : ℕ) : Prop :=
  ∀ s t : Finset (Fin n), CanonicalPair C s t → s.card + t.card ≤ d

def SourceConventions {n : ℕ} (C : Code n) : Prop :=
  (∅ : Finset (Fin n)) ∈ C ∧
    (∀ i : Fin n, ∃ c ∈ C, i ∈ c) ∧
    ∀ i j : Fin n, i ≠ j → ∃ c ∈ C, ¬ (i ∈ c ↔ j ∈ c)

structure CodeInput where
  n : ℕ
  words : List (Finset (Fin n))

def inputCode (a : CodeInput) : Code a.n := {c | c ∈ a.words}

def encodeInput (a : CodeInput) : List (Option Bool) :=
  List.replicate a.n (some true) ++ [none] ++
    a.words.flatMap (fun c =>
      List.ofFn (fun i : Fin a.n => some (decide (i ∈ c))) ++ [none])

def PolynomialDegreeTest (d : ℕ) : Prop :=
  ∃ f : CodeInput → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encodeInput Computability.encodeBool f) ∧
      ∀ a : CodeInput, SourceConventions (inputCode a) →
        (f a = true ↔ DegreeAtMost (inputCode a) d)

end MindUploadOpen.CanonicalDegree


