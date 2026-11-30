-- Prove2me | Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
-- name    : PseudorandomLib_FiniteProb
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:27:18.684445+00:00
-- url     : https://prove2.me/theorems/b66135f1-7158-5acb-8e77-fe0c0ddd9637
-- title:
--   Finite Prob
-- statement:
--   Definitions and structural lemmas for Finite Prob, from Juan Pablo Traverso Gianini (jtraverso/moser-tardos; see pinned Apache-2.0 LICENSE and source headers)'s pinned The Moser-Tardos theorem (algorithmic Lovasz Local Lemma) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Pseudorandom
open Finset
section Basic
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
def IsPMF (P : ι → α → ℝ) : Prop := (∀ i a, 0 ≤ P i a) ∧ ∀ i, ∑ a, P i a = 1
def pw (P : ι → α → ℝ) (ω : ι → α) : ℝ := ∏ i, P i (ω i)
def pE (P : ι → α → ℝ) (f : (ι → α) → ℝ) : ℝ := ∑ ω, pw P ω * f ω
open Classical in
/-- Probability of an event in the product space. -/
noncomputable def pProb (P : ι → α → ℝ) (S : (ι → α) → Prop) : ℝ :=
  pE P (fun ω => if S ω then 1 else 0)
variable {P : ι → α → ℝ}
end Basic
section Transport
variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype α]
end Transport
end Pseudorandom


