-- Prove2me | Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
-- name    : DensityHalesJewett_DensityIncrement_CorrelatedFibers
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:47:18.496173+00:00
-- url     : https://prove2.me/theorems/83ba1927-2de5-596c-988d-6830a68a9353
-- title:
--   Correlated Fibers
-- statement:
--   Definitions and structural lemmas for Correlated Fibers, from Gabriel Dahia (gdahia/DensityHalesJewett; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned The density Hales-Jewett theorem and Szemeredi's theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/DensityIncrement/CorrelatedFibers.lean

module
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters
public import Definitions.hex_6b.hex_1d.Def_DensityHalesJewett_Insensitive
public import Mathlib.Tactic.Linarith
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset
open Combinatorics
open scoped BigOperators
namespace DensityHalesJewett
def IsLineFree {α ι : Type*} (A : Finset (ι → α)) : Prop :=
  ∀ l : Combinatorics.Line α ι, ∃ a, l a ∉ A
def pullback {η α ι : Type*} [Fintype (η → α)] [DecidableEq (ι → α)]
    (V : Combinatorics.Subspace η α ι)
    (A : Finset (ι → α)) : Finset (η → α) :=
  Finset.univ.filter fun x ↦ V x ∈ A
noncomputable def correlatedFibersParameters (k m : ℕ) (δ : ℝ) : ℕ :=
  max m (Parameters.m₀ k δ)
noncomputable def correlatedFibersLines (k m : ℕ) (δ : ℝ) : ℕ :=
  max 1 (GrahamRothschild.bound (k + 1) 2 (correlatedFibersParameters k m δ))
noncomputable def correlatedFibersBound (k m : ℕ) (δ : ℝ) : ℕ :=
  Subspace.variableCutFibersBound (k + 1) (correlatedFibersLines k m δ)
    (Parameters.η k δ ^ 2 / 2)
def suffixPullback {α η ι κ : Type*} [Fintype (η → α)]
    [DecidableEq (ι ⊕ κ → α)] (V : Combinatorics.Subspace η α ι)
    (A : Finset (ι ⊕ κ → α)) (y : κ → α) : Finset (η → α) :=
  Finset.univ.filter fun x ↦ Sum.elim (V x) y ∈ A
def suffixLines {k m : ℕ} {ι κ : Type*}
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    [DecidableEq (ι ⊕ κ → Fin (k + 1))]
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) ι)
    (A : Finset (ι ⊕ κ → Fin (k + 1))) (y : κ → Fin (k + 1)) :
    Finset (Combinatorics.Line (Fin k) (Fin m)) :=
  Finset.univ.filter fun l ↦ ∀ a, Sum.elim (V (Fin.castSucc ∘ l a)) y ∈ A
def Subspace.fixSuffix {α η ι κ : Type*} (V : Combinatorics.Subspace η α ι)
    (y : κ → α) : Combinatorics.Subspace η α (ι ⊕ κ) where
  idxFun := Sum.elim V.idxFun (Sum.inl ∘ y)
  proper e := by
    obtain ⟨i, hi⟩ := V.proper e
    exact ⟨Sum.inl i, hi⟩
def Subspace.fixSuffixReindex {α η ι κ ζ : Type*} (e : ι ⊕ κ ≃ ζ)
    (V : Combinatorics.Subspace η α ι) (y : κ → α) :
    Combinatorics.Subspace η α ζ :=
  (Subspace.fixSuffix V y).reindex (Equiv.refl _) (Equiv.refl _) e
noncomputable def manyLinesBound (k m : ℕ) (δ : ℝ) : ℕ :=
  correlatedFibersBound k m δ
end DensityHalesJewett


