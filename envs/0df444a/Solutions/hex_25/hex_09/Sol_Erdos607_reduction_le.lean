-- Prove2me | solution 1 for Erdos607.reduction_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:42:15.197057+00:00
-- url     : https://prove2.me/submissions/0a384457-9d24-4860-b7ee-261a850d8bfe

module
public import Mathlib
public import Definitions.hex_e4.hex_e8.Def_Erdos607_Proof
public import Theorems.hex_ac.hex_6b.Thm_Erdos607_A_in_pbdProfileSets

set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open Erdos607
namespace Erdos607
theorem _root_.solution (n : ℕ) :
    (achievable n).ncard ≤ (pbdProfileSets n).card := by
  have hsub : achievable n ⊆ (↑(pbdProfileSets n) : Set (Finset ℕ)) := by
    intro S hS
    obtain ⟨P, hP, hS⟩ := hS
    have hmem := A_in_pbdProfileSets n P hP
    simpa [achievable, hS] using hmem
  have hncard : (achievable n).ncard ≤ (↑(pbdProfileSets n) : Set (Finset ℕ)).ncard :=
    ncard_le_ncard hsub
  have hncard2 : (↑(pbdProfileSets n) : Set (Finset ℕ)).ncard = (pbdProfileSets n).card := by
    simp [ncard_coe_finset]
  simpa [hncard2] using hncard
end Erdos607
