-- Prove2me | solution 1 for Erdos607.blocks_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:18:55.872341+00:00
-- url     : https://prove2.me/submissions/8118094d-d424-4f79-b788-43ea428d9262

module
public import Mathlib
public import Definitions.hex_e4.hex_e8.Def_Erdos607_Proof

set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open Erdos607
namespace Erdos607
theorem _root_.solution (P : Finset (ℝ × ℝ)) (B : Finset (ℝ × ℝ))
    (hB : B ∈ blocks P) : B ⊆ P := by
  have hB' : B ∈ (Finset.biUnion P (fun p => Finset.image (fun q => collinearSet P p q) (P.erase p))).filter (fun B => 2 ≤ B.card) := by
    simpa [blocks] using hB
  have hBf : B ∈ Finset.biUnion P (fun p => Finset.image (fun q => collinearSet P p q) (P.erase p)) :=
    (Finset.mem_filter.mp hB').1
  rcases (Finset.mem_biUnion.mp hBf) with ⟨p, hp, hBim⟩
  rcases (Finset.mem_image.mp hBim) with ⟨q, hq, rfl⟩
  intro z hz
  rw [collinearSet] at hz
  exact (Finset.mem_filter.mp hz).1
end Erdos607
