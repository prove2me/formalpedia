-- Prove2me | solution 1 for ThreeSum.LightWantedJoin.meets_w3sum_ac885d1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:10:53.955346+00:00
-- url     : https://prove2.me/submissions/246363ed-71f7-4453-bb56-d082c946afa4

import Definitions.hex_66.hex_3b.Def_Submission_ThreeSum_LightWantedRow
import Definitions.hex_37.hex_9d.Def_Submission_ThreeSum_WantedPairs
import Definitions.hex_1e.hex_3c.Def_Submission_ThreeSum_LightWantedJoin
import Theorems.hex_37.hex_65.Thm_Light_Ends_iteLast
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_f1.hex_b8.Thm_Light_SegN_of_sameOutside
import Theorems.hex_9d.hex_5c.Thm_Light_Seg_of_sameOutside
import Theorems.hex_12.hex_8f.Thm_Light_getElem_powList
import Theorems.hex_1a.hex_92.Thm_Light_length_powList
import Theorems.hex_6a.hex_65.Thm_Light_sameFrame_cons_cons
import Theorems.hex_28.hex_2d.Thm_Light_sameFrame_cons_nil
import Theorems.hex_23.hex_a8.Thm_Light_sameFrame_nil
import Theorems.hex_fb.hex_aa.Thm_Light_sameFrame_nil_cons
import Definitions.hex_40.hex_b4.Def_WeightedCache3SUM_Alias_04c57512725a2a98
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_15.hex_d0.Thm_ThreeSum_Arithmetic_missWeight_zero
import Theorems.hex_14.hex_8d.Thm_ThreeSum_BlockCoefficientRows_mapRow_fin
import Theorems.hex_82.hex_48.Thm_ThreeSum_BlockCoefficientRows_occurrenceIndices_fin
import Theorems.hex_60.hex_62.Thm_ThreeSum_BlockEncoding_leftSubset_fromSubsets
import Theorems.hex_76.hex_b9.Thm_ThreeSum_BlockEncoding_rightSubset_fromSubsets
import Theorems.hex_63.hex_12.Thm_ThreeSum_BlockEncoding_row_leftSubset
import Theorems.hex_86.hex_7b.Thm_ThreeSum_BlockEncoding_row_outputSubset
import Theorems.hex_d8.hex_f6.Thm_ThreeSum_BlockEncoding_row_rightSubset
import Theorems.hex_63.hex_22.Thm_ThreeSum_BlockIndex_coordEquiv_val
import Theorems.hex_19.hex_c3.Thm_ThreeSum_BlockIndex_indexSet_card
import Theorems.hex_de.hex_2a.Thm_ThreeSum_BlockIndex_indexSet_subset
import Theorems.hex_92.hex_9d.Thm_ThreeSum_BlockIndex_indexSet_union
import Theorems.hex_2e.hex_df.Thm_ThreeSum_BlockIndex_index_unindex
import Theorems.hex_3c.hex_66.Thm_ThreeSum_BlockIndex_mem_indexSet
import Theorems.hex_bf.hex_5f.Thm_ThreeSum_BlockIndex_unindex_index
import Theorems.hex_a6.hex_14.Thm_ThreeSum_BlockRows_flat_row
import Theorems.hex_0e.hex_ff.Thm_ThreeSum_BlockRows_mem_flat
import Theorems.hex_31.hex_17.Thm_ThreeSum_BlockRows_mem_join
import Theorems.hex_f2.hex_7f.Thm_ThreeSum_BlockRows_mem_prefixIndices
import Theorems.hex_cd.hex_ac.Thm_ThreeSum_BlockRows_mem_row
import Theorems.hex_66.hex_a2.Thm_ThreeSum_BlockRows_row_flat
import Theorems.hex_dd.hex_00.Thm_ThreeSum_BlockRows_row_inter
import Theorems.hex_b8.hex_60.Thm_ThreeSum_BlockRows_row_join
import Theorems.hex_8f.hex_b4.Thm_ThreeSum_BlockRows_row_sdiff
import Theorems.hex_13.hex_af.Thm_ThreeSum_BlockRows_row_union
import Theorems.hex_b6.hex_2e.Thm_ThreeSum_CyclicFold_asPolynomial_replicate_zero
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_4d.hex_f7.Thm_ThreeSum_Karatsuba_asPolynomial_coeff
import Theorems.hex_6e.hex_a8.Thm_ThreeSum_Karatsuba_asPolynomial_minus
import Theorems.hex_6f.hex_17.Thm_ThreeSum_Karatsuba_asPolynomial_negate
import Theorems.hex_01.hex_44.Thm_ThreeSum_Karatsuba_asPolynomial_plus
import Theorems.hex_23.hex_78.Thm_ThreeSum_Karatsuba_asPolynomial_shift
import Theorems.hex_40.hex_fc.Thm_ThreeSum_Karatsuba_length_minus
import Theorems.hex_d7.hex_80.Thm_ThreeSum_Karatsuba_length_negate
import Theorems.hex_ef.hex_4f.Thm_ThreeSum_Karatsuba_length_plus
import Theorems.hex_ec.hex_24.Thm_ThreeSum_Karatsuba_length_shift
import Theorems.hex_bc.hex_9d.Thm_ThreeSum_Karatsuba_minus_getD
import Theorems.hex_ee.hex_36.Thm_ThreeSum_Karatsuba_plus_getD
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Definitions.hex_a9.hex_f0.Def_WeightedCache3SUM_Alias_fe1d986d2522f297
import Definitions.hex_f4.hex_a7.Def_WeightedCache3SUM_Alias_9c326f345c0ba28d
import Definitions.hex_92.hex_3d.Def_WeightedCache3SUM_Alias_d7235e9f603abd3f
import Definitions.hex_d9.hex_23.Def_WeightedCache3SUM_Alias_cd0e44d57dc54f82
import Theorems.hex_8c.hex_0e.Thm_ThreeSum_LightHistogram_count_succ
import Theorems.hex_a0.hex_5b.Thm_ThreeSum_LightHistogram_count_zero
import Definitions.hex_70.hex_43.Def_WeightedCache3SUM_Alias_54cf43efc96d8adf
import Theorems.hex_ba.hex_e2.Thm_ThreeSum_LightKaratsuba_window_sub
import Definitions.hex_cd.hex_d7.Def_WeightedCache3SUM_Alias_eb65baeba73fd57c
import Definitions.hex_36.hex_a6.Def_WeightedCache3SUM_Alias_3b3552e2795ab46d
import Definitions.hex_a4.hex_0e.Def_WeightedCache3SUM_Alias_3252ff1ef14149f2
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_e2.hex_26.Def_WeightedCache3SUM_Alias_d061ef657958844a
import Definitions.hex_b6.hex_b6.Def_WeightedCache3SUM_Alias_e1d95931a2ead3e4
import Theorems.hex_09.hex_58.Thm_ThreeSum_LightModuloCounts_Procs_meets
import Definitions.hex_a2.hex_95.Def_WeightedCache3SUM_Alias_03cdb09d18890d4e
import Definitions.hex_0e.hex_d6.Def_WeightedCache3SUM_Alias_aeb4de5e6b301b55
import Definitions.hex_62.hex_49.Def_WeightedCache3SUM_Alias_375bd97fc128be02
import Definitions.hex_3f.hex_7e.Def_WeightedCache3SUM_Alias_9b3006da0fcbdf4e
import Theorems.hex_8f.hex_c2.Thm_ThreeSum_LightScaleArray_meets
import Definitions.hex_55.hex_91.Def_WeightedCache3SUM_Alias_5471e369d555e9e5
import Theorems.hex_1a.hex_09.Thm_ThreeSum_OneHotMask_extend_fin
import Theorems.hex_56.hex_8b.Thm_ThreeSum_OneHotMask_mem_natPositions
import Theorems.hex_e9.hex_c2.Thm_ThreeSum_SourceBuckets_Stored_read_bucket
import Theorems.hex_35.hex_64.Thm_ThreeSum_SourceBuckets_count_mono
import Theorems.hex_b7.hex_83.Thm_ThreeSum_SourceBuckets_offset_le
import Theorems.hex_be.hex_6b.Thm_ThreeSum_SourceBuckets_offset_succ
import Theorems.hex_c9.hex_7d.Thm_ThreeSum_SourceBuckets_offset_zero
import Theorems.hex_7b.hex_92.Thm_ThreeSum_SubsetAddress_isMask_zero
import Theorems.hex_3b.hex_95.Thm_ThreeSum_SubsetAddress_layerOffset_zero
import Theorems.hex_75.hex_0d.Thm_ThreeSum_SubsetAddress_natPositions_card
import Theorems.hex_28.hex_92.Thm_ThreeSum_SubsetAddress_weight_zero
import Theorems.hex_b7.hex_b3.Thm_ThreeSum_WantedPairs_cells_append
import Theorems.hex_72.hex_9a.Thm_ThreeSum_WantedPairs_cells_length
import Theorems.hex_a3.hex_11.Thm_ThreeSum_WantedPairs_count_mono
import Theorems.hex_be.hex_32.Thm_ThreeSum_WantedPairs_count_succ
import Theorems.hex_6b.hex_a9.Thm_ThreeSum_WantedPairs_count_zero
import Theorems.hex_3f.hex_02.Thm_ThreeSum_WantedPairs_pairs_length
import Theorems.hex_8c.hex_5d.Thm_ThreeSum_WantedPairs_pairs_succ
import Theorems.hex_c2.hex_01.Thm_ThreeSum_WantedPairs_pairs_zero
import Definitions.hex_2f.hex_a1.Def_WeightedCache3SUM_Alias_4080c44d3b82d55b
attribute [local simp] Light.getElem_powList
attribute [local simp] Light.length_powList
attribute [local simp] Light.sameFrame_cons_cons
attribute [local simp] Light.sameFrame_cons_nil
attribute [local simp] Light.sameFrame_nil
attribute [local simp] Light.sameFrame_nil_cons
attribute [local simp] Light.toNat_natCast_add_natCast
attribute [local simp] ThreeSum.Arithmetic.missWeight_zero
attribute [local simp] ThreeSum.BlockCoefficientRows.mapRow_fin
attribute [local simp] ThreeSum.BlockCoefficientRows.occurrenceIndices_fin
attribute [local simp] ThreeSum.BlockEncoding.leftSubset_fromSubsets
attribute [local simp] ThreeSum.BlockEncoding.rightSubset_fromSubsets
attribute [local simp] ThreeSum.BlockEncoding.row_leftSubset
attribute [local simp] ThreeSum.BlockEncoding.row_outputSubset
attribute [local simp] ThreeSum.BlockEncoding.row_rightSubset
attribute [local simp] ThreeSum.BlockIndex.coordEquiv_val
attribute [local simp] ThreeSum.BlockIndex.indexSet_card
attribute [local simp] ThreeSum.BlockIndex.indexSet_subset
attribute [local simp] ThreeSum.BlockIndex.indexSet_union
attribute [local simp] ThreeSum.BlockIndex.index_unindex
attribute [local simp] ThreeSum.BlockIndex.mem_indexSet
attribute [local simp] ThreeSum.BlockIndex.unindex_index
attribute [local simp] ThreeSum.BlockRows.flat_row
attribute [local simp] ThreeSum.BlockRows.mem_flat
attribute [local simp] ThreeSum.BlockRows.mem_join
attribute [local simp] ThreeSum.BlockRows.mem_prefixIndices
attribute [local simp] ThreeSum.BlockRows.mem_row
attribute [local simp] ThreeSum.BlockRows.row_flat
attribute [local simp] ThreeSum.BlockRows.row_inter
attribute [local simp] ThreeSum.BlockRows.row_join
attribute [local simp] ThreeSum.BlockRows.row_sdiff
attribute [local simp] ThreeSum.BlockRows.row_union
attribute [local simp] ThreeSum.CyclicFold.asPolynomial_replicate_zero
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_coeff
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_minus
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_negate
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_plus
attribute [local simp] ThreeSum.Karatsuba.asPolynomial_shift
attribute [local simp] ThreeSum.Karatsuba.length_minus
attribute [local simp] ThreeSum.Karatsuba.length_negate
attribute [local simp] ThreeSum.Karatsuba.length_plus
attribute [local simp] ThreeSum.Karatsuba.length_shift
attribute [local simp] ThreeSum.Karatsuba.minus_getD
attribute [local simp] ThreeSum.Karatsuba.plus_getD
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices
attribute [local simp] ThreeSum.LightHistogram.count_zero
attribute [local simp] ThreeSum.LightKaratsuba.window_sub
attribute [local simp] ThreeSum.OneHotMask.extend_fin
attribute [local simp] ThreeSum.OneHotMask.mem_natPositions
attribute [local simp] ThreeSum.SourceBuckets.offset_zero
attribute [local simp] ThreeSum.SubsetAddress.isMask_zero
attribute [local simp] ThreeSum.SubsetAddress.layerOffset_zero
attribute [local simp] ThreeSum.SubsetAddress.natPositions_card
attribute [local simp] ThreeSum.SubsetAddress.weight_zero
attribute [local simp] ThreeSum.WantedPairs.count_zero
attribute [local simp] ThreeSum.WantedPairs.pairs_zero
set_option autoImplicit false
open ThreeSum ThreeSum.LightWantedJoin
open Light SourceBuckets WantedPairs
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {lim : Limits} {P : Program}
namespace ThreeSum.LightWantedJoin
theorem _root_.solution {pMain pRow keys offsets flat NR M dst : ℕ} (hmain : P[pMain]? = some (body pMain pRow))
    (hrow : P[pRow]? = some LightWantedRow.body) (left right : ℕ → ℕ) (hright : ∀ j < NR, right j < M) :
    ∀ n d : ℕ,
      ∀ μ : ℕ → ℤ,
        (lim.space : ℤ) ≤ lim.word →
          keys + n ≤ dst →
            offsets + M + 1 ≤ dst →
              flat + NR ≤ dst →
                dst + 2 * count left right NR n ≤ lim.space →
                  d + n + 2 ≤ lim.depth →
                    (∀ i < n, left i < M) →
                      (∀ i < n, μ (keys + i) = (left i : ℤ)) →
                        Stored μ right NR M offsets flat →
                          Meets lim P pMain d [keys, offsets, flat, n, NR, M, dst] μ (time left right NR n)
                            (fun r ν =>
                              r = (count left right NR n : ℤ) ∧
                                Seg ν dst (cells (pairs μ offsets flat left n)) ∧ Kept μ ν dst) :=
  by
  intro n
  induction n with
  | zero =>
    intro d μ hw hkeys hoffsets hflat hspace hd hleft hread H
    apply Meets.of_body hmain
    unfold body time
    refine Ends.iteLast (fun h => False.elim (by simpa using h)) (fun _ => ?_)
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      refine _root_.Light.Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, ]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, ] <;> omega)
      try with_unfolding_none refine _root_.Light.Ends.skip ?_
    exact ⟨rfl, by simp [cells], fun _ _ => rfl⟩
  | succ n ih =>
    intro d μ hw hkeys hoffsets hflat hspace hd hleft hread H
    let previous := count left right NR n
    let size := LightHistogram.count right (left n) NR
    let start := offset right NR (left n)
    have htotal : count left right NR (n + 1) = previous + size := count_succ left right NR n
    have hspace' : dst + 2 * (previous + size) ≤ lim.space := by rwa [htotal] at hspace
    have hcode := hleft n (by omega)
    have hstart : start ≤ NR := offset_le hright (by omega)
    have hend : start + size ≤ NR :=
      by
      have hh := offset_le hright (show left n + 1 ≤ M by omega)
      rw [offset_succ] at hh
      exact hh
    have hprevious : previous ≤ count left right NR (n + 1) := count_mono left right NR (by omega)
    have hpreviousWord : (previous : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (show previous ≤ lim.space by omega)).trans hw
    have hsizeWord : (size : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (show size ≤ lim.space by omega)).trans hw
    apply Meets.of_body hmain
    unfold body time
    refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simp at h))
    have hprev :=
      ih (d + 1) μ hw (by omega) hoffsets hflat (by omega) (by omega) (fun i hi => hleft i (by omega))
        (fun i hi => hread i (by omega)) H
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      first
      | refine _root_.Light.Ends.callToThen (hprev _ (by omega)) ?_ ?_ ?_ ?_
      | refine _root_.Light.Ends.callToThen hprev ?_ ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, LightWantedRow.time]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [LightWantedRow.time] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 => omega
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, LightWantedRow.time] <;> omega)
      on_goal -1 => (rintro prev μ₁ ⟨hprev, hstored, hkeep₁⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
    have hreadCode : μ₁ (keys + n) = (left n : ℤ) := (hkeep₁ _ (by omega)).trans (hread n (by omega))
    have hreadCodeZ : μ₁ (((keys : ℤ) + (n : ℤ)).toNat) = (left n : ℤ) :=
      by
      rw [show ((keys : ℤ) + (n : ℤ)).toNat = keys + n by omega]
      exact hreadCode
    have hreadStart : μ₁ (offsets + left n) = (start : ℤ) := (hkeep₁ _ (by omega)).trans (H.offsets (left n) (by omega))
    have hreadStartZ : μ₁ (((offsets : ℤ) + (left n : ℤ)).toNat) = (start : ℤ) :=
      by
      rw [show ((offsets : ℤ) + (left n : ℤ)).toNat = offsets + left n by omega]
      exact hreadStart
    have hreadStop : μ₁ (offsets + left n + 1) = ((start + size : ℕ) : ℤ) := by
      rw [hkeep₁ _ (by omega), Nat.add_assoc, H.offsets (left n + 1) (by omega), offset_succ]
    have hreadStopZ : μ₁ (((offsets : ℤ) + (left n : ℤ) + 1).toNat) = ((start + size : ℕ) : ℤ) :=
      by
      rw [show ((offsets : ℤ) + (left n : ℤ) + 1).toNat = offsets + left n + 1 by omega]
      exact hreadStop
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      refine _root_.Light.Ends.setToThen (n : ℕ) ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, LightWantedRow.time]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [LightWantedRow.time] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, LightWantedRow.time] <;> omega)
      try with_unfolding_none refine _root_.Light.Ends.skip ?_
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      refine _root_.Light.Ends.setToThen (left n : ℕ) ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, hreadCodeZ,
              LightWantedRow.time]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [hreadCodeZ, LightWantedRow.time] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, hreadCodeZ, LightWantedRow.time] <;> omega)
      try with_unfolding_none refine _root_.Light.Ends.skip ?_
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      refine _root_.Light.Ends.setToThen (start : ℕ) ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, hreadStartZ,
              LightWantedRow.time]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [hreadStartZ, LightWantedRow.time] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, hreadStartZ, LightWantedRow.time] <;> omega)
      try with_unfolding_none refine _root_.Light.Ends.skip ?_
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      refine _root_.Light.Ends.setToThen (size : ℕ) ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, hreadStopZ,
              LightWantedRow.time]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [hreadStopZ, LightWantedRow.time] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, hreadStopZ, LightWantedRow.time] <;> omega)
      try with_unfolding_none refine _root_.Light.Ends.skip ?_
    have hflatRead (t : ℕ) (ht : t < size) : μ₁ (flat + start + t) = μ (flat + start + t) := hkeep₁ _ (by omega)
    have hrowValues (t : ℕ) (ht : t < size) : |μ₁ (flat + start + t)| ≤ lim.word :=
      by
      obtain ⟨j, hj, _, _, hjRead⟩ := H.read_bucket hright hcode ht
      rw [hflatRead t ht, hjRead, Int.abs_natCast]
      exact (Int.ofNat_le.mpr (show j ≤ lim.space by omega)).trans hw
    have hc :=
      LightWantedRow.meets (d := d + 1) (μ := μ₁) (left := n) (src := flat) (start := start) (n := size) (dst := dst)
        (previous := previous) hrow hw (by omega) hspace' ((Int.ofNat_le.mpr (show n ≤ lim.space by omega)).trans hw)
        hrowValues
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      first
      | refine _root_.Light.Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
      | refine _root_.Light.Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, hprev, previous,
              size, LightWantedRow.time]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [hprev, previous, size, LightWantedRow.time] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 => omega
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, hprev, previous, size,
              LightWantedRow.time] <;> omega)
      on_goal -1 => (rintro unused μ₂ ⟨hout, hkeep₂⟩; try with_unfolding_none refine _root_.Light.Ends.skip ?_)
    have hnew : Seg μ₂ (dst + 2 * previous) (cells (row μ offsets flat left n)) :=
      by
      apply row_segment H hright hcode
      intro t ht
      exact ⟨(hout t ht).1, (hout t ht).2.trans (hflatRead t ht)⟩
    have holdLen : (cells (pairs μ offsets flat left n)).length = 2 * previous := by
      rw [cells_length, pairs_length H n (fun i hi => hleft i (by omega))]
    have hold : Seg μ₂ dst (cells (pairs μ offsets flat left n)) :=
      hstored.of_sameOutside hkeep₂ (Or.inl (by rw [holdLen]))
    focus
      ((first
          | refine _root_.Light.Ends.seqSelf ?_
          | refine _root_.Light.Ends.skipLast ?_);
        (repeat
            with_unfolding_none
              first
              | refine _root_.Light.Ends.seqAssoc ?_
              | refine _root_.Light.Ends.skipThen ?_))
      refine _root_.Light.Ends.setToThen (count left right NR (n + 1) : ℕ) ?_ ?_ ?_
      on_goal -1 =>
        first
        | ( simp only [_root_.Light.Stmt.blockCost, _root_.Light.Cond.cost, _root_.Light.Expr.cost,
              _root_.List.map_cons, _root_.List.map_nil, _root_.List.sum_cons, _root_.List.sum_nil, htotal, hprev,
              previous, size, LightWantedRow.time]
            first
            | omega
            | (ring_nf; omega))
        | omega
        |
          (simp [htotal, hprev, previous, size, LightWantedRow.time] <;> first
              | omega
              | (ring_nf; omega))
      on_goal -1 =>
        ( (try have := _root_.Light.Std.space_le (by assumption))
          (try have := _root_.Light.Std.const_le (by assumption))
          simp [_root_.Light.Limits.Addr, _root_.abs_le, -_root_.abs_mul, htotal, hprev, previous, size,
              LightWantedRow.time] <;> omega)
      try with_unfolding_none refine _root_.Light.Ends.skip ?_
    refine ⟨rfl, ?_, ?_⟩
    · rw [pairs_succ, cells_append]
      apply seg_append.mpr
      exact ⟨hold, by simpa only [holdLen] using hnew⟩
    · intro a ha
      change μ₂ a = μ a
      exact (hkeep₂ a (Or.inl (by omega))).trans (hkeep₁ a ha)
end ThreeSum.LightWantedJoin
