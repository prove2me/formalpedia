-- Prove2me | solution 1 for Montgomery.exists_fracDecomp_of_minDegree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:44.543006+00:00
-- url     : https://prove2.me/submissions/4db1ddc5-8284-4a0e-b795-6dc60a7de0dc

module
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
public import Theorems.hex_f7.hex_c6.Thm_Montgomery_blowUp_isPartite
public import Theorems.hex_a9.hex_51.Thm_Montgomery_card_P_blowUp
public import Theorems.hex_75.hex_d6.Thm_Montgomery_card_nbrIn_blowUp
public import Theorems.hex_e6.hex_c2.Thm_Montgomery_blowUp_divisible
public import Theorems.hex_a4.hex_a4.Thm_Montgomery_exists_fracDecomp_of_blowUp
public import Theorems.hex_14.hex_0d.Thm_Montgomery_exists_fracDecomp


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Montgomery
theorem _root_.solution (hr : 3 ≤ r) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, (1 - 1 / (10 ^ 6 * (r : ℝ) ^ 3)) * Fintype.card V ≤ G.degree v) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ p q, G.Adj p q → load r G w p q = 1 := by
  have hD : Dense (blowUp G r) Prod.snd (Fintype.card V) (1 / (10 ^ 6 * (r : ℝ) ^ 3)) := by
    refine ⟨blowUp_isPartite, card_P_blowUp, ?_, by positivity⟩
    rintro ⟨x, i⟩ j hj
    rw [card_nbrIn_blowUp hj]
    exact hdeg x
  obtain ⟨ŵ, hŵ0, hŵ⟩ := exists_fracDecomp hr hD blowUp_divisible
  exact exists_fracDecomp_of_blowUp (by omega) hŵ0 hŵ
end Montgomery
