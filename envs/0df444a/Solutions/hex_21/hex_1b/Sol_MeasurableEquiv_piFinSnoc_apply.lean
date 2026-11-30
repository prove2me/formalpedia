-- Prove2me | solution 1 for MeasurableEquiv.piFinSnoc_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:39:18.11727+00:00
-- url     : https://prove2.me/submissions/11d6eb1f-c565-4e48-b01a-f9b76f6d5865

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Definitions.hex_84.hex_e4.Def_StdSimplexMeasure_PiSnoc

set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
public section
open MeasurableEquiv
namespace MeasurableEquiv
theorem _root_.solution {n : ℕ} (α : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (α i)]
    (p : ((i : Fin n) → α i.castSucc) × α (Fin.last n)) :
    piFinSnoc α p = Fin.snoc p.1 p.2 :=
  rfl
end MeasurableEquiv
