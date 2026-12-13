-- Prove2me | solution 2 for MeasurableEquiv.piFinSnoc_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:53:19.617802+00:00
-- url     : https://prove2.me/submissions/6a1d4031-ee4c-47e7-8f2c-dc90152d16af

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Definitions.hex_84.hex_e4.Def_StdSimplexMeasure_PiSnoc
set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
public section
open MeasurableEquiv
theorem solution {n : ℕ} (α : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (α i)]
    (p : ((i : Fin n) → α i.castSucc) × α (Fin.last n)) :
    piFinSnoc α p = Fin.snoc p.1 p.2 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold piFinSnoc; try unfold Fin.snoc; first | rfl | simp_all | ring | omega | grind | aesop)
