-- Prove2me | solution 1 for DensityHalesJewett.IsInsensitive.intersectionTilingBound_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:02:04.544797+00:00
-- url     : https://prove2.me/submissions/d9cf7a4f-9e53-49c1-9001-81166fc7563a

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Preorder.Finite
public import Definitions.hex_6b.hex_1d.Def_DensityHalesJewett_Insensitive

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.IsInsensitive
namespace DensityHalesJewett.IsInsensitive
theorem _root_.solution (k r m n : ℕ) (hDHJ : HasDensityHJ k)
    (hr₀ : 1 ≤ r) (hrk : r ≤ k) (hm : 1 ≤ m)
    {β : ℝ} (hβ₀ : 0 < β)
    (hn : intersectionTilingBound k r m β ≤ n) :
    IntersectionTilingSufficient k r m β n := by
  classical
  rw [intersectionTilingBound,
    dif_pos ⟨hDHJ, hr₀, hrk, hm, hβ₀⟩] at hn
  exact Nat.find_spec
    (exists_eventually_intersectionTilingSufficient k r m hDHJ hr₀ hrk hm hβ₀) n hn
end DensityHalesJewett.IsInsensitive
