-- Prove2me | solution 1 for DynApproxIdx.Main.native_packed_row_reference_bounds
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T13:27:43.443855+00:00
-- url     : https://prove2.me/submissions/d9d51132-09fe-4b8d-9c16-6713777f0c13

import Definitions.hex_1e.hex_da.Def_DynApproxIdx_Main_NativePackedRowReferenceBounds
import Theorems.hex_d5.hex_e1.Thm_DynApproxIdx_Main_native_concrete_replacement_rows

open DynApproxIdx.Main.NativePackedRowReferenceBounds
open DynApproxIdx.Main.NativeReplacementTree
open DynApproxIdx.Main.NumericParsePass
open DynApproxIdx.Main.NativeConcreteReplacementRows

private theorem spelledIdsBound {L : List DynApproxIdx.Main.ParseSymbol} {ids : List ℕ}
    {symbols : List DynApproxIdx.Main.ParseSymbol}
    (hspell : DynApproxIdx.Main.NumericParsePass.spells L ids symbols) :
    ∀ id ∈ ids, id < L.length := by
  induction hspell with
  | nil => simp
  | cons h hs ih =>
      intro id hid
      rcases List.mem_cons.mp hid with rfl | ht
      · exact (List.getElem?_eq_some_iff.mp h).choose
      · exact ih id ht

theorem solution : DynApproxIdx.Main.NativePackedRowReferenceBounds.Spec := by
  intro t xs L symbols hspell r hr
  have hrows := DynApproxIdx.Main.native_concrete_replacement_rows t xs
  have hmem : r.2 ∈ (DynApproxIdx.Main.NativeReplacementTree.namedRows t xs).map Prod.snd :=
    List.mem_map.mpr ⟨r, hr, rfl⟩
  rw [hrows.2.2] at hmem
  exact spelledIdsBound hspell r.2 hmem
