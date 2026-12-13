-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_prepared_layout_from_global_references
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T13:57:01.005818+00:00
-- url     : https://prove2.me/submissions/b0237919-79e8-480c-b32f-ae10334d9562

import Definitions.hex_36.hex_15.Def_DynApproxIdx_Main_NativeGoodCanonicalPreparedLayoutFromGlobalReferences
import Theorems.hex_c7.hex_bb.Thm_DynApproxIdx_Main_native_good_prepared_context_edge_from_global_reference_bounds
import Theorems.hex_a7.hex_61.Thm_DynApproxIdx_Main_native_good_canonical_prepared_layout_assembly

open DynApproxIdx.Main.NativeGoodCanonicalPreparedLayoutFromGlobalReferences
open DynApproxIdx.Main.NativeGoodPreparedContextEdgeFromGlobalReferenceBounds
open DynApproxIdx.Main.NativeGoodCanonicalPreparedLayoutAssembly
open DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynApproxIdx.Main.NativeParseLevelsReferenceBounds
open DynApproxIdx.Main.NativeParseLevels
open DynApproxIdx.Main.NativeEditFringes
open DynApproxIdx.Main.DualPatchFringes
open DynApproxIdx.Main.NativePatchRelay
open DynApproxIdx.Main.NativeNumericFormation
open DynApproxIdx.Main.NativeMeasuredSplice
open DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.FixedScaleController
open DynApproxIdx.Main.DirectoryParseRepair
open DynApproxIdx.Main.SignatureArena
open DynApproxIdx.Main.NativeRunBoundaries
open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeFaithfulExtend

theorem solution : DynApproxIdx.Main.NativeGoodCanonicalPreparedLayoutFromGlobalReferences.Spec := by
  intro ops arenas D H top U rows xs dones decs names s L j i bo bn before after himage hbounds hj hname
    hcontrol hi hbefore hafter hBandOld hBandNew hOldBeyond hNewBeyond hdisjoint hplane hzero hfit
    hcontextFloor hseparate
  have hsymbols : ∀ id, id ∈ one
      (DynApproxIdx.Main.NativeEditFringes.left (ops j) (names j)
        ((DynApproxIdx.Main.NativeEditFringes.sequence (decs j) (DynApproxIdx.Main.DualPatchFringes.form (xs j))).take i)) ++
      one (DynApproxIdx.Main.NativeEditFringes.right (ops j) (names j)
        ((DynApproxIdx.Main.NativeEditFringes.sequence (decs j) (DynApproxIdx.Main.DualPatchFringes.form (xs j))).drop
          (i + before.length))) → ∃ z, L[id]? = some z := by
    intro id hid
    rcases List.mem_append.mp hid with hleft | hright
    · exact DynApproxIdx.Main.native_good_prepared_context_edge_from_global_reference_bounds ops arenas
        D H top U rows xs dones decs names s L j i himage hbounds hj hname id
        (List.mem_append.mpr (Or.inl hleft))
    · exact DynApproxIdx.Main.native_good_prepared_context_edge_from_global_reference_bounds ops arenas
        D H top U rows xs dones decs names s L j (i + before.length) himage hbounds hj hname id
        (List.mem_append.mpr (Or.inr hright))
  exact DynApproxIdx.Main.native_good_canonical_prepared_layout_assembly ops arenas D H top U rows xs
    dones decs names s j i bo bn before after L himage hj hcontrol hi hbefore hafter hBandOld
    hBandNew hOldBeyond hNewBeyond hdisjoint hsymbols hplane hzero hfit hcontextFloor hseparate
