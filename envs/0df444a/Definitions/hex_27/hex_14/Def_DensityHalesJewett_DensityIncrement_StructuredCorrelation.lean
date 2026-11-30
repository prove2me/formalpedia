-- Prove2me | Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
-- name    : DensityHalesJewett_DensityIncrement_StructuredCorrelation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:48:26.443237+00:00
-- url     : https://prove2.me/theorems/2714541b-4d0f-5e6e-b391-ad23c23137c1
-- title:
--   Structured Correlation
-- statement:
--   Definitions and structural lemmas for Structured Correlation, from Gabriel Dahia (gdahia/DensityHalesJewett; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned The density Hales-Jewett theorem and Szemeredi's theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/StructuredCorrelation.lean

module
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Theorems.hex_5c.hex_15.Thm_P2M_DensityHalesJewett_Parameters___pos_cbbd8dd6ec1a

set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
open Combinatorics
open scoped BigOperators
namespace DensityHalesJewett
lemma exists_restrictedParameterWords_decay {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ₀ : 0 < δ) :
    ∃ m : ℕ, ((k : ℝ) / (k + 1)) ^ m < Parameters.η k δ := by
  apply exists_pow_lt_of_lt_one (Parameters.η_pos hk hδ₀)
  apply (div_lt_one (by positivity : 0 < (k + 1 : ℝ))).mpr
  norm_num
noncomputable def insensitiveIntersectionDimension (k : ℕ) (δ : ℝ) : ℕ := by
  classical
  exact if h : 2 ≤ k ∧ 0 < δ then
    Nat.find (exists_restrictedParameterWords_decay h.1 h.2)
  else 0
def replaceLastLetter {k m : ℕ} (i : Fin k) (x : Fin m → Fin (k + 1)) :
    Fin m → Fin (k + 1) :=
  fun c ↦ if x c = Fin.last k then i.castSucc else x c
def endpointFamily {k m n : ℕ}
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (i : Fin k) : Finset (Fin m → Fin (k + 1)) :=
  Finset.univ.filter fun x ↦ V (replaceLastLetter i x) ∈ A
def restrictedParameterWords (k m : ℕ) : Finset (Fin m → Fin (k + 1)) :=
  Finset.univ.filter fun x ↦ ∀ c, x c ≠ Fin.last k
def lineEndpoint {k m : ℕ} (l : Combinatorics.Line (Fin k) (Fin m)) :
    Fin m → Fin (k + 1) :=
  fun c ↦
    match l.idxFun c with
    | none => Fin.last k
    | some a => a.castSucc
def firstFailurePiece {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) (i : Fin k) : Finset X :=
  (C i)ᶜ ∩ Finset.univ.filter fun x ↦ ∀ j, j < i → x ∈ C j
def firstFailureFamily {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) (i : Fin k) : Fin k → Finset X :=
  fun j ↦ if j < i then C j else if j = i then (C j)ᶜ else Finset.univ
end DensityHalesJewett


