-- Prove2me | solution 1 for MeasureTheory.volume_preserving_piFinSnoc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:18.179984+00:00
-- url     : https://prove2.me/submissions/7e0ff26a-7b84-4ab8-9737-3d85d061dfd8

module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Definitions.hex_84.hex_e4.Def_StdSimplexMeasure_PiSnoc
public import Theorems.hex_ad.hex_9f.Thm_MeasureTheory_measurePreserving_piFinSnoc

set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
public section
open MeasureTheory
namespace MeasureTheory
theorem _root_.solution {n : ℕ} (α : Fin (n + 1) → Type*)
    [∀ i, MeasureSpace (α i)] [∀ i, SigmaFinite (volume : Measure (α i))] :
    MeasurePreserving (MeasurableEquiv.piFinSnoc α) :=
  measurePreserving_piFinSnoc fun i ↦ (volume : Measure (α i))
end MeasureTheory
