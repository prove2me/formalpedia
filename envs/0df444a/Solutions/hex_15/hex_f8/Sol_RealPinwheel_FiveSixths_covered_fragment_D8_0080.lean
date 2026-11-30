-- Prove2me | solution 1 for RealPinwheel.FiveSixths.covered_fragment_D8_0080
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-18T07:33:57.205137+00:00
-- url     : https://prove2.me/submissions/c1da4241-0cda-4501-a4d5-ce953c6cc1f2

import Definitions.hex_a3.hex_22.Def_RealPinwheel_FiveSixths_FragmentTreeD8_0080
import Theorems.hex_00.hex_72.Thm_RealPinwheel_FiveSixths_fragment_sound
open RealPinwheel.FiveSixths
private def fragmentComputed {n : ℕ} (N : ℕ) (codes : ℕ → CycleCode)
    (Γ : List (LinearAtom n)) : LinearFragment n → Bool
  | .empty c => combinationCheck Γ c (falseAtom n)
  | .word j cs => linearCoverCheck N codes Γ (.word j cs)
  | .split i p q st l r => decide (0 < q) &&
      fragmentComputed N codes (upperAtom i p q st :: Γ) l &&
      fragmentComputed N codes (complementAtom (upperAtom i p q st) :: Γ) r
  | .hole => false
private theorem fragmentComputed_sound {n : ℕ} (N : ℕ) (codes : ℕ → CycleCode)
    (Γ : List (LinearAtom n)) (tree : LinearFragment n)
    (h : fragmentComputed N codes Γ tree = true) : fragmentObligations N codes Γ tree := by
  induction tree generalizing Γ with
  | empty c => exact h
  | word j cs => exact h
  | hole => simp [fragmentComputed] at h
  | split i p q st l r ihl ihr =>
    simp only [fragmentComputed, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, ihl _ h.1.2, ihr _ h.2⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution (d : Fin 8 → ℝ) (hΓ : ∀ a ∈ ((upperAtom (⟨0, by decide⟩ : Fin 8) 3 16 false) :: (complementAtom (upperAtom (⟨5, by decide⟩ : Fin 8) 1 13 false)) :: (complementAtom (upperAtom (⟨1, by decide⟩ : Fin 8) 3 20 false)) :: (complementAtom (upperAtom (⟨4, by decide⟩ : Fin 8) 1 10 false)) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 8) 1 6 false)) :: (complementAtom (upperAtom (⟨5, by decide⟩ : Fin 8) 1 18 false)) :: (complementAtom (upperAtom (⟨3, by decide⟩ : Fin 8) 1 8 true)) :: (complementAtom (upperAtom (⟨4, by decide⟩ : Fin 8) 7 102 false)) :: (complementAtom (upperAtom (⟨3, by decide⟩ : Fin 8) 1 12 false)) :: (complementAtom (upperAtom (⟨2, by decide⟩ : Fin 8) 7 60 false)) :: (complementAtom (upperAtom (⟨1, by decide⟩ : Fin 8) 1 8 false)) :: (upperAtom (⟨0, by decide⟩ : Fin 8) 1 4 true) :: (complementAtom (upperAtom (⟨0, by decide⟩ : Fin 8) 2 15 false)) :: initialAtoms 8 8 : List (LinearAtom 8)), a.Holds d) :
    ∃ j : Fin 3725, codeBox (codeFunctionD8 j.val) d := by
  have hc : fragmentObligations 3725 codeFunctionD8 fragmentContextD8_0080 fragmentTreeD8_0080 := by
    unfold fragmentTreeD8_0080
    apply fragmentComputed_sound
    decide +kernel
  exact fragment_sound 3725 codeFunctionD8 fragmentContextD8_0080 fragmentTreeD8_0080 hc d hΓ
