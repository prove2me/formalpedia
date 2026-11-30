-- Prove2me | solution 1 for Hlawka398.tails
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T15:36:31.908322+00:00
-- url     : https://prove2.me/submissions/2b0415f3-a9d2-4047-8d32-5ff0e0eb6cfe

import Theorems.hex_83.hex_25.Thm_Hlawka398_t0
import Theorems.hex_be.hex_51.Thm_Hlawka398_t1
import Theorems.hex_7d.hex_6c.Thm_Hlawka398_t2
import Theorems.hex_2b.hex_dd.Thm_Hlawka398_t3
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false

namespace HlawkaSchatten.MiddlePrimal

abbrev PositiveOrdered (p k A d : ℝ) (X : Fin 3 → Fin 3 → ℝ) (o : Fin 3 → Fin 3 → Fin 3) : Prop :=
  OrderedChart p k A d X o (fun _ _ => true) ∧ ∀ i, o i 0=i

theorem permutation_main_0 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=0) : o=![0,1,2] ∨ o=![0,2,1] := by
  revert o
  decide

theorem permutation_main_1 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=1) : o=![1,0,2] ∨ o=![1,2,0] := by
  revert o
  decide

theorem permutation_main_2 (o : Fin 3 → Fin 3) (ho : Function.Bijective o)
    (h0 : o 0=2) : o=![2,0,1] ∨ o=![2,1,0] := by
  revert o
  decide


theorem positive_chart_eight_orders {p k A d : ℝ} {Y : (Fin 3 → Fin 3 → ℝ)} {o : Fin 3 → Fin 3 → Fin 3}
    (hY : PositiveOrdered p k A d Y o) :
    ∃ b : Fin 3 → Bool, o = fun i =>
      ![if b 0 then ![0,2,1] else ![0,1,2],
        if b 1 then ![1,2,0] else ![1,0,2],
        if b 2 then ![2,1,0] else ![2,0,1]] i := by
  rcases permutation_main_0 (o 0) (hY.1.permutation 0) (hY.2 0) with h₀ | h₀ <;>
    rcases permutation_main_1 (o 1) (hY.1.permutation 1) (hY.2 1) with h₁ | h₁ <;>
    rcases permutation_main_2 (o 2) (hY.1.permutation 2) (hY.2 2) with h₂ | h₂
  · exact ⟨![false,false,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,false,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,true,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![false,true,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,false,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,false,true],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,true,false],by funext i; fin_cases i <;> assumption⟩
  · exact ⟨![true,true,true],by funext i; fin_cases i <;> assumption⟩


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def upperFrameOrders : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![
  ![![0,1,2],![1,0,2],![2,0,1]], ![![0,1,2],![1,0,2],![2,1,0]],
  ![![0,1,2],![1,2,0],![2,0,1]], ![![0,1,2],![1,2,0],![2,1,0]],
  ![![0,2,1],![1,0,2],![2,0,1]], ![![0,2,1],![1,0,2],![2,1,0]],
  ![![0,2,1],![1,2,0],![2,0,1]], ![![0,2,1],![1,2,0],![2,1,0]]]

private theorem has_upper_frame_order : ∀ b : Fin 3 → Bool, ∃ i : Fin 8, upperFrameOrders i =
    fun j => ![if b 0 then ![0,2,1] else ![0,1,2],
      if b 1 then ![1,2,0] else ![1,0,2],
      if b 2 then ![2,1,0] else ![2,0,1]] j := by
  decide +kernel

theorem upperFrameOrders_complete {p k A d : ℝ} {X : (Fin 3 → Fin 3 → ℝ)}
    {o : Fin 3 → Fin 3 → Fin 3} (hX : PositiveOrdered p k A d X o) :
    ∃ i : Fin 8, upperFrameOrders i=o := by
  obtain ⟨b,hb⟩ := positive_chart_eight_orders hX
  obtain ⟨i,hi⟩ := has_upper_frame_order b
  exact ⟨i,hi.trans hb.symm⟩


end HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (199/50 : ℝ)≤p) (hb : p≤(4 : ℝ)) (X : Fin 3 → Fin 3 → ℝ) (o : Fin 3 → Fin 3 → Fin 3)
    (h : (OrderedChart p (145913/100000 : ℝ) (1870989/1000000 : ℝ) (758787/1000000 : ℝ) X o (fun _ _ => true) ∧ ∀ i, o i 0=i)) : pair X 0 1≤(2/5:ℝ)*pair X 0 0 := by
  obtain ⟨i,hi⟩ := upperFrameOrders_complete h
  fin_cases i
  · have ho : o=![![0,1,2],![1,0,2],![2,0,1]] := hi.symm.trans (by decide +kernel)
    have ht := h.1
    rw [ho] at ht
    exact Hlawka398.t0 p ha hb 0 X ht
  · have ho : o=![![0,1,2],![1,0,2],![2,1,0]] := hi.symm.trans (by decide +kernel)
    have ht := h.1
    rw [ho] at ht
    exact Hlawka398.t0 p ha hb 1 X ht
  · have ho : o=![![0,1,2],![1,2,0],![2,0,1]] := hi.symm.trans (by decide +kernel)
    have ht := h.1
    rw [ho] at ht
    exact Hlawka398.t1 p ha hb 0 X ht
  · have ho : o=![![0,1,2],![1,2,0],![2,1,0]] := hi.symm.trans (by decide +kernel)
    have ht := h.1
    rw [ho] at ht
    exact Hlawka398.t1 p ha hb 1 X ht
  · have ho : o=![![0,2,1],![1,0,2],![2,0,1]] := hi.symm.trans (by decide +kernel)
    have ht := h.1
    rw [ho] at ht
    exact Hlawka398.t2 p ha hb 0 X ht
  · have ho : o=![![0,2,1],![1,0,2],![2,1,0]] := hi.symm.trans (by decide +kernel)
    have ht := h.1
    rw [ho] at ht
    exact Hlawka398.t2 p ha hb 1 X ht
  · have ho : o=![![0,2,1],![1,2,0],![2,0,1]] := hi.symm.trans (by decide +kernel)
    have ht := h.1
    rw [ho] at ht
    exact Hlawka398.t2 p ha hb 2 X ht
  · have ho : o=![![0,2,1],![1,2,0],![2,1,0]] := hi.symm.trans (by decide +kernel)
    have ht := h.1
    rw [ho] at ht
    exact Hlawka398.t3 p ha hb 0 X ht

#print axioms solution
