-- Prove2me | Definitions.hex_84.hex_e4.Def_StdSimplexMeasure_PiSnoc
-- name    : StdSimplexMeasure_PiSnoc
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T22:51:28.012727+00:00
-- url     : https://prove2.me/theorems/84e48769-60ae-457f-9fed-231650ad5169
-- title:
--   Pi Snoc
-- statement:
--   Definitions and structural lemmas for Pi Snoc, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PiSnoc.lean

module
public import Mathlib.MeasureTheory.Constructions.Pi
set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
@[expose] public section
namespace MeasurableEquiv
def piFinSnoc {n : ℕ} (α : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (α i)] :
    ((i : Fin n) → α i.castSucc) × α (Fin.last n) ≃ᵐ (∀ i, α i) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv p := by simp
  right_inv f := by simp [Fin.snoc_init_self]
  measurable_toFun := measurable_pi_iff.2 fun i ↦ i.lastCases
    (by simpa [Fin.snoc_last] using! measurable_snd)
    (fun j ↦ by
      simpa [Fin.snoc_castSucc] using! (measurable_pi_apply j).comp measurable_fst)
  measurable_invFun := Measurable.prodMk
    (measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.castSucc)
    (measurable_pi_apply _)
end MeasurableEquiv
namespace MeasureTheory
end MeasureTheory


