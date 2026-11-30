-- Prove2me | Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
-- name    : PlanksLean_Overlap_Approx
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:10:11.719977+00:00
-- url     : https://prove2.me/theorems/b227f2ba-2c80-5251-b58a-70c756d8c814
-- title:
--   Approx
-- statement:
--   Definitions and structural lemmas for Approx, from Arseniy Akopyan (egor-bakaev/planks-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Area stability of planar plank covers and Bezdek's annulus theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Approx.lean

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
set_option autoImplicit true
@[expose] public section
@[expose] public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
namespace Annulus
def nPieces (Q : Plank) (w : ℝ) : ℕ := ⌊Q.width / w⌋₊ + 1
def piece (Q : Plank) {w : ℝ} (hw : 0 < w) (j : ℕ) : Plank where
  n := Q.n
  norm_n := Q.norm_n
  a := Q.mid - nPieces Q w * w / 2 + j * w
  b := Q.mid - nPieces Q w * w / 2 + j * w + w
  a_le_b := by linarith
def enlarged (Q : Plank) (w : ℝ) : Set Plane := {x | |inner ℝ x Q.n - Q.mid| ≤ nPieces Q w * w / 2}
section Family
variable {ι : Type*} [Fintype ι]
def pieceFam (P : ι → Plank) {w : ℝ} (hw : 0 < w) :
    (Σ i : ι, Fin (nPieces (P i) w)) → Plank :=
  fun p => piece (P p.1) hw p.2
end Family
end Annulus
end


