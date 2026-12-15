-- Prove2me | solution 1 for sudoku16_xor_weight55_optimal_pair_support_for_exterior_models
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T01:10:34.623177+00:00
-- url     : https://prove2.me/submissions/90946199-53f5-4f89-8abf-b3ce55945f6b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_33.hex_f9.Thm_sudoku16_xor_weight55_exterior_cell_exclusions_characterize_catalogue
import Theorems.hex_d4.hex_b9.Thm_sudoku16_xor_weight55_exterior_cell_exclusions_residual_obligation
import Definitions.hex_06.hex_5b.Def_sudoku16_xor_weight55_minimum_residual_pair_presentation

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024
set_option Elab.async false
open ExteriorPairJoin Weight55Exterior Weight55Switch
private def ix (p : Fin 14) (j : Fin 16) := Weight55Panels.index (panel p) j.val
private def blockerLit (t : Fin 397) (i : Nat) := 2*i + if layout t i then 1 else 0
private theorem exteriorSigns : ∀ (t : Fin 397) (p : Fin 14) (j : Fin 16),
    (block t.val).testBit (blockerLit t (ix p j)) = true := by decide +kernel
private theorem atCell {a t} (ag : Agrees a t) (p : Fin 14) (j : Fin 16) :
    a (ix p j) = layout t (ix p j) := by
  by_contra ne
  apply ag
  refine ⟨blockerLit t (ix p j),exteriorSigns t p j,?_⟩
  cases hb : layout t (ix p j) <;> cases ha : a (ix p j) <;>
    simp_all [blockerLit,FastRUP.holds,Nat.add_div]
private theorem read_congr (n : Nat) (f g : Nat → Bool) (h : ∀ j < n, f j = g j) :
    ExteriorPairJoin.read f n = ExteriorPairJoin.read g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [ExteriorPairJoin.read]
    rw [h 0 (by omega)]
    rw [ih _ _ (fun j hj => h (j+1) (by omega))]
private theorem seedCell : ∀ q : Fin 8, ∃ p : Fin 14, ∃ j : Fin 16, ix p j = seed q.val := by decide +kernel
theorem solution : ∀ a : Nat → Bool, Weight55Exterior.Model a → ¬ Weight55Switch.Anchored a → ∀ e ∈ ResidualPairMinimum.selected, ResidualPairMinimum.Supports (ExteriorPairJoin.words a) e := by
  intro a model outside e _
  obtain ⟨t,ag⟩ := (sudoku16_xor_weight55_exterior_cell_exclusions_characterize_catalogue a model).1 (sudoku16_xor_weight55_exterior_cell_exclusions_residual_obligation a model outside)
  have off : Outside t := by
    intro anchored
    apply outside
    intro q
    obtain ⟨p,j,hj⟩ := seedCell q
    exact (hj ▸ atCell ag p j).trans (anchored q)
  have hw (p : Fin 14) : words a p = exteriorRow t p :=
    read_congr 16 (fun j => a (Weight55Panels.index (panel p) j)) (fun j => layout t (Weight55Panels.index (panel p) j)) (fun j hj => atCell ag p ⟨j,hj⟩)
  exact ⟨t,off,hw _,hw _⟩
