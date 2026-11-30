-- Prove2me | solution 1 for DeciSigma1.Readers.StructuralReader.firstRejection_eq_of_rejected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T13:12:07.080879+00:00
-- url     : https://prove2.me/submissions/1be8b4c0-f5d9-4ba1-a905-51ea99b11cb2

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Definitions.hex_2e.hex_93.Def_LeanPool_DeciSigma1_Automata_Basic
public import Mathlib.Order.Nat
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Finset.Prod
public import Definitions.hex_7e.hex_a8.Def_LeanPool_DeciSigma1_Readers_Basic
public import Theorems.hex_40.hex_f5.Thm_DeciSigma1_Readers_StructuralReader_firstRejection_spec

set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Readers
open DeciSigma1.Automata
variable {α S : Type} {k : ℕ}
open Table
open DeciSigma1.Readers.StructuralReader
variable (M : StructuralReader α S k)
variable {M}
namespace DeciSigma1.Readers.StructuralReader
theorem _root_.solution
    {M : StructuralReader α S k} {W : Fin k → List α}
    {i : Fin k} (h : M.Eligible W i) {a : ℕ}
    (hr : M.rejected (M.runPrefix W i a) = true)
        (hb : ∀ a' < a, M.rejected (M.runPrefix W i a') = false) :
    M.firstRejection W i = a := by
  obtain ⟨_, h2, h3⟩ := StructuralReader.firstRejection_spec h
  rcases lt_trichotomy (M.firstRejection W i) a with hlt | heq | hgt
  · rw [hb _ hlt] at h2; exact absurd h2 Bool.false_ne_true
  · exact heq
  · rw [h3 _ hgt] at hr; exact absurd hr Bool.false_ne_true
end DeciSigma1.Readers.StructuralReader
