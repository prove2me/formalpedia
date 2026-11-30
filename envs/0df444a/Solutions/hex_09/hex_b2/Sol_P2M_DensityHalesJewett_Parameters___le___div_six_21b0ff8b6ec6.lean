-- Prove2me | solution 1 for P2M_DensityHalesJewett_Parameters___le___div_six_21b0ff8b6ec6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:13.511222+00:00
-- url     : https://prove2.me/submissions/cc043f81-a8fb-4f28-a423-d1d2be2181f5

module
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
public import Mathlib.Tactic.Linarith
public import Definitions.hex_0c.hex_49.Def_DensityHalesJewett_DensityIncrement_Parameters

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.Parameters
namespace DensityHalesJewett.Parameters
theorem _root_.solution (k : ℕ) (δ : ℝ) : η k δ ≤ δ / 6 := by
  unfold η
  exact (min_le_right _ _).trans (min_le_right _ _)
end DensityHalesJewett.Parameters
