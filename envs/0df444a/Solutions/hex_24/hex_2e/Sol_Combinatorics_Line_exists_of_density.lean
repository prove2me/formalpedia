-- Prove2me | solution 1 for Combinatorics.Line.exists_of_density
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:26.382136+00:00
-- url     : https://prove2.me/submissions/3953b6a6-48f4-4e60-839a-48337d0a8c24

module
public import Definitions.hex_6a.hex_37.Def_DensityHalesJewett_DensityIncrement
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.LinearCombination
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
public import Theorems.hex_bb.hex_af.Thm_Combinatorics_Line_densityTheoremBound_spec

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open Combinatorics Combinatorics.Line
namespace Combinatorics.Line
theorem _root_.solution (α : Type*) [Fintype α] (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : densityTheoremBound (Fintype.card α) δ ≤ n)
    (A : Finset (Fin n → α)) (hAδ : δ * (Fintype.card α : ℝ) ^ n ≤ #A) :
    ∃ l : Line α (Fin n), ∀ x : α, l x ∈ A :=
  densityTheoremBound_spec α δ hδ n hn A hAδ
end Combinatorics.Line
