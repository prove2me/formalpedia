-- Prove2me | solution 1 for DensityHalesJewett.Subspace.wordMap_compose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:43:31.467742+00:00
-- url     : https://prove2.me/submissions/1255ab5a-b0be-4949-b23f-2d80c986465d

module
public import Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace
public import Mathlib.Data.Finite.Prod
public import Mathlib.Data.Finite.Sum
public import Definitions.hex_66.hex_ac.Def_DensityHalesJewett_Canonization
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.Subspace
variable {α η θ ι : Type*}
namespace DensityHalesJewett.Subspace
theorem _root_.solution (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α η)
    (x : θ → Option α) : wordMap (compose V W) x = wordMap V (wordMap W x) := by
  funext i
  cases h : V.idxFun i <;> simp [wordMap, compose, h]
end DensityHalesJewett.Subspace
