-- Prove2me | solution 1 for Formalism.ExponentWindows.greedy_seq_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:35:13.046354+00:00
-- url     : https://prove2.me/submissions/ae7e9e4c-667d-4654-bc77-f37521094fce

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
import Theorems.hex_49.hex_44.Thm_Formalism_ExponentWindows_greedyStep_spec
import Theorems.hex_bb.hex_35.Thm_Formalism_ExponentWindows_greedyStep_add
import Theorems.hex_ec.hex_17.Thm_Formalism_ExponentWindows_greedySeq_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ} {A F : ℕ → Prop}
namespace Formalism.ExponentWindows
theorem _root_.solution (hj : 1 ≤ j) (hn : 0 < n) (hFA : ∀ y, F y → A y) (hF0 : F 0)
    (hFper : ∀ y, F (y + n) ↔ F y) (hAper : ∀ y, A (y + n) ↔ A y)
    (hsp : ∀ y, F y → ∀ i, 1 ≤ i → i < j → ¬ F (y + i))
    (hup : ∀ x, A x → (∀ i, 1 ≤ i → i < j → ¬ F (x + i)) →
      ¬ (A (x + j) ∧ ∀ i, j < i → i < 2 * j → ¬ F (x + i)) →
      ∃ y, x < y ∧ y ≤ x + 3 * j + 1 ∧ F y) :
    greedySeq j A F 0 = 0 ∧
    (∀ m, greedySeq j A F m + j ≤ greedySeq j A F (m + 1) ∧
      greedySeq j A F (m + 1) ≤ greedySeq j A F m + 3 * j + 1) ∧
    (∀ m, A (greedySeq j A F m)) ∧
    (∀ y, F y → ∃ m, greedySeq j A F m = y) ∧
    ∃ M, ∀ m, greedySeq j A F (m + M) = greedySeq j A F m + n := by
  classical
  set x := greedySeq j A F with hxdef
  have hinv : ∀ m, A (x m) ∧ ∀ i, 1 ≤ i → i < j → ¬ F (x m + i) := by
    intro m
    induction m with
    | zero => exact ⟨hFA 0 hF0, by simpa [hxdef, greedySeq] using hsp 0 hF0⟩
    | succ m ih =>
      obtain ⟨-, -, h3, h4, -⟩ := greedyStep_spec hFA hn hF0 hFper hsp hup (x m) ih.1 ih.2
      exact ⟨h3, h4⟩
  have hstep : ∀ m, x m + j ≤ x (m + 1) ∧ x (m + 1) ≤ x m + 3 * j + 1 ∧
      (∀ y, F y → x m < y → x (m + 1) ≤ y) := by
    intro m
    obtain ⟨h1, h2, -, -, h5⟩ := greedyStep_spec hFA hn hF0 hFper hsp hup (x m) (hinv m).1 (hinv m).2
    exact ⟨h1, h2, h5⟩
  have hx0 : x 0 = 0 := rfl
  have hgrow : ∀ m, m ≤ x m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => have := (hstep m).1; omega
  have hhit : ∀ y, F y → ∃ m, x m = y := by
    intro y hy
    have hex : ∃ m, y < x m := ⟨y + 1, by have := hgrow (y + 1); omega⟩
    have hm1 : y < x (Nat.find hex) := Nat.find_spec hex
    have hm1pos : Nat.find hex ≠ 0 := by
      intro h; rw [h, hx0] at hm1; omega
    obtain ⟨p, hp⟩ : ∃ p, Nat.find hex = p + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hle : x p ≤ y := by
      have := Nat.find_min hex (show p < Nat.find hex by omega)
      omega
    rcases hle.lt_or_eq with hlt | heq
    · exfalso
      have := (hstep p).2.2 y hy hlt
      rw [hp] at hm1
      omega
    · exact ⟨p, heq⟩
  have hFn : F n := by simpa using (hFper 0).mpr hF0
  obtain ⟨M, hM⟩ := hhit n hFn
  refine ⟨hx0, fun m => ⟨(hstep m).1, (hstep m).2.1⟩, fun m => (hinv m).1, hhit, M, ?_⟩
  intro m
  induction m with
  | zero => simp [hM, hx0]
  | succ m ih =>
    rw [show m + 1 + M = (m + M) + 1 by ring, hxdef, greedySeq_succ, greedySeq_succ, ← hxdef, ih,
      greedyStep_add hn hF0 hFper hAper]
end Formalism.ExponentWindows
