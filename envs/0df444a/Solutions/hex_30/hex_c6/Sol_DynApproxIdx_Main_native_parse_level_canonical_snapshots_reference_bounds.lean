-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_level_canonical_snapshots_reference_bounds
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T14:22:46.31742+00:00
-- url     : https://prove2.me/submissions/1205aae3-097d-471c-a657-a38e21e32415

import Definitions.hex_d8.hex_9f.Def_DynApproxIdx_Main_NativeParseLevelCanonicalSnapshotsReferenceBounds

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelCanonicalSnapshotsReferenceBounds
open DynApproxIdx.Main.NativeParseLevelCanonicalVocabularySnapshots
open DynApproxIdx.Main.NativeParseLevelsReferenceBounds
open DynApproxIdx.Main.NumericParsePass
open DynApproxIdx.Main.OrderedNameTable

theorem solution : NativeParseLevelCanonicalSnapshotsReferenceBounds.Spec := by
  intro H xs snapshots decs names global hcanonical j hj e he
  rcases hcanonical j hj with ⟨hmodel, hprefix, _, _⟩
  rcases hmodel.2.2.2 e he with ⟨symbol, hget, _⟩
  rcases List.getElem?_eq_some_iff.mp hget with ⟨hindex, _⟩
  exact hindex.trans_le hprefix.length_le
