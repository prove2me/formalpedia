-- Prove2me | solution 1 for DensityHalesJewett.incrementBound_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:05:36.900741+00:00
-- url     : https://prove2.me/submissions/748cf7a4-4693-4af5-8fc3-57a38de9463a

module
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k d : ℕ} (hk : 2 ≤ k) (hDHJ : HasDensityHJ k) (hd : 1 ≤ d)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {n : ℕ} (hn : incrementBound k d δ ≤ n) :
    ∃ m, 1 ≤ m ∧
      insensitiveIntersectionDimension k δ ≤ m ∧
      manyLinesBound k m δ ≤ n ∧
      IsInsensitive.intersectionTilingBound k k d
        (Parameters.γ k δ ^ 2 / (4 * (k : ℝ))) ≤ m := by
  classical
  unfold incrementBound at hn
  exact Nat.find_spec (exists_eventually_incrementBoundSufficient k d δ) n hn
    hk hDHJ hd hδ₀ hδ₁
end DensityHalesJewett
