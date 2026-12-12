-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_edge_cells
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T14:53:55.778412+00:00
-- url     : https://prove2.me/submissions/1d71cde1-7e04-4c46-80dd-367fcf5d4445

import Definitions.hex_bb.hex_b5.Def_DynApproxIdx_Main_NativeGoodCanonicalEdgeCells

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodCanonicalEdgeCells
open DynApproxIdx.Main.NativePatchRelay
open DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.DualPatchFringes
open DynApproxIdx.Main.NativeRunBoundaries
open DynApproxIdx.Main.RangeTree.RAM

theorem solution : NativeGoodCanonicalEdgeCells.Spec := by
  intro R wb sb bo bn mo mn L s left right hsymbols hplane hzero hfit hseparate
  have build (ix m : ℕ) (which : ∀ id, id ∈ one left ++ one right →
      ¬active ix m (wb + id) ∧ ¬active ix m (sb + id)) :
      edgeCells R wb sb ix m (NativePatchRelay.spelling L) (fun _ => false) s left right := by
    intro id hid
    obtain ⟨x, hx⟩ := hsymbols id hid
    obtain ⟨hindex, hwidth, hwb, hsb⟩ := hfit id hid
    obtain ⟨hwbAway, hsbAway⟩ := which id hid
    have hword : s.mem (wb + id) = NativePatchRelay.spelling L id := by
      calc
        s.mem (wb + id) = x.spell.length := hplane id x hx
        _ = NativePatchRelay.spelling L id := by simp [NativePatchRelay.spelling, hx]
    have hside : s.mem (sb + id) = (if (fun _ : ℕ => false) id then 1 else 0) := by
      simpa using hzero id hid
    exact ⟨hindex, hwidth, hwb, hsb, hwbAway, hsbAway, hword, hside⟩
  have hold : ∀ id, id ∈ one left ++ one right →
      ¬active bo mo (wb + id) ∧ ¬active bo mo (sb + id) := by
    intro id hid
    exact ⟨(hseparate id hid).1, (hseparate id hid).2.1⟩
  have hnew : ∀ id, id ∈ one left ++ one right →
      ¬active bn mn (wb + id) ∧ ¬active bn mn (sb + id) := by
    intro id hid
    exact ⟨(hseparate id hid).2.2.1, (hseparate id hid).2.2.2⟩
  exact ⟨build bo mo hold, build bn mn hnew⟩
