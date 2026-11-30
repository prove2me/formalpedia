-- Prove2me | solution 1 for DensityHalesJewett.Subspace.exists_restrictAlphabet_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:34.773619+00:00
-- url     : https://prove2.me/submissions/391b3fd7-6acd-4106-b8af-0cc94ade9b0a

module
public import Definitions.hex_3f.hex_1a.Def_DensityHalesJewett_GrahamRothschild
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Theorems.hex_dc.hex_0b.Thm_DensityHalesJewett_Subspace_restrictAlphabetBound_spec

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.Subspace
namespace DensityHalesJewett.Subspace
theorem _root_.solution {k : ℕ} (hDHJ : HasDensityHJ k)
    (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : restrictAlphabetBound k m δ ≤ n)
    (A : Finset (Fin n → Fin (k + 1)))
    (hA : δ * (k + 1 : ℝ) ^ n ≤ #A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      restrictAlphabet V Fin.castSuccEmb ⊆ A :=
  restrictAlphabetBound_spec hDHJ m hm δ hδ n hn A hA
end DensityHalesJewett.Subspace
