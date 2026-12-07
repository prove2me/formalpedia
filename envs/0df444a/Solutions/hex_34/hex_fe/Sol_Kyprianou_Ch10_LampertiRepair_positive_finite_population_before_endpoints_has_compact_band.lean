-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.positive_finite_population_before_endpoints_has_compact_band
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:27:44.69664+00:00
-- url     : https://prove2.me/submissions/81f30082-4ad1-4f95-8b4b-18e7de5f4597

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Finset.Lattice.Fold

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution (f : Time → Mass) (T : Time)
    (hVal : ∀ t ∈ Icc 0 T, 0 < f t ∧ f t < ⊤)
    (hR : ∀ t, Tendsto f (𝓝[≥] t) (𝓝 (f t)))
    (hL : ∀ t > 0, ∃ l : Mass, Tendsto f (𝓝[<] t) (𝓝 l))
    (hNoDown : ∀ t > 0, ∀ l : Mass, Tendsto f (𝓝[<] t) (𝓝 l) → l ≤ f t)
    (hNoZero : ∀ t > 0, Tendsto f (𝓝[<] t) (𝓝 (0 : Mass)) → f t = 0) :
    ∃ d D : Time, 0 < d ∧ ∀ t ∈ Icc 0 T, (d : Mass) < f t ∧ f t < (D : Mass) := by
  have hBetween {z : Mass} (hz : 0 < z) (hzTop : z < ⊤) :
      ∃ d D : Time, 0 < d ∧ (d : Mass) < z ∧ z < (D : Mass) := by
    obtain ⟨a,_,ha,haz⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hz
    obtain ⟨b,_,hzb,_⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hzTop
    exact ⟨Real.toNNReal a,Real.toNNReal b,ENNReal.coe_lt_coe.mp ha,haz,hzb⟩
  have hLocal (t : Icc (0 : Time) T) : ∃ (U : Set Time) (d D : Time),
      IsOpen U ∧ t.1 ∈ U ∧ 0 < d ∧ ∀ s ∈ U, (d : Mass) < f s ∧ f s < (D : Mass) := by
    obtain ⟨dR,DR,hdR,hLo,hUp⟩ := hBetween (hVal t.1 t.2).1 (hVal t.1 t.2).2
    have H := hR t.1 (Ioo_mem_nhds hLo hUp)
    obtain ⟨r,hr,hRR⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp H
    by_cases ht : 0 < t.1
    · obtain ⟨l,hl⟩ := hL t.1 ht
      have hl0 : 0 < l := by
        by_contra! h
        have h0 : l = 0 := le_antisymm h bot_le
        exact (hVal t.1 t.2).1.ne' (hNoZero t.1 ht (h0 ▸ hl))
      have hlTop : l < ⊤ := (hNoDown t.1 ht l hl).trans_lt (hVal t.1 t.2).2
      obtain ⟨dL,DL,hdL,hd,hD⟩ := hBetween hl0 hlTop
      obtain ⟨s,hs,hSS⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).mp (hl (Ioo_mem_nhds hd hD))
      refine ⟨Ioo s r,min dL dR,max DL DR,isOpen_Ioo,⟨hs,hr⟩,lt_min hdL hdR,?_⟩
      intro a ha
      by_cases haj : a < t.1
      · have hb := hSS ⟨ha.1,haj⟩
        exact ⟨(ENNReal.coe_le_coe.mpr (min_le_left _ _)).trans_lt hb.1,
          hb.2.trans_le (ENNReal.coe_le_coe.mpr (le_max_left _ _))⟩
      · have hb := hRR ⟨le_of_not_gt haj,ha.2⟩
        exact ⟨(ENNReal.coe_le_coe.mpr (min_le_right _ _)).trans_lt hb.1,
          hb.2.trans_le (ENNReal.coe_le_coe.mpr (le_max_right _ _))⟩
    · have h0 : t.1 = 0 := le_antisymm (le_of_not_gt ht) zero_le
      exact ⟨Iio r,dR,DR,isOpen_Iio,hr,hdR,
        fun a ha => hRR ⟨h0.symm ▸ zero_le,ha⟩⟩
  choose U d D hOpen hMem hDpos hBand using hLocal
  have hCover : Icc (0 : Time) T ⊆ ⋃ j, U j :=
    fun t ht => mem_iUnion.mpr ⟨⟨t,ht⟩,hMem ⟨t,ht⟩⟩
  obtain ⟨S,hS⟩ := isCompact_Icc.elim_finite_subcover U hOpen hCover
  have h0 : (0 : Time) ∈ Icc 0 T := ⟨le_rfl,zero_le⟩
  obtain ⟨j,hj,_⟩ := mem_iUnion₂.mp (hS h0)
  have hn : S.Nonempty := ⟨j,hj⟩
  let a := S.inf' hn d
  let b := S.sup' hn D
  have hPos : 0 < a := (Finset.lt_inf'_iff hn).mpr (fun i _ => hDpos i)
  refine ⟨a,b,hPos,?_⟩
  intro t ht
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hS ht)
  have hA : a ≤ d i := Finset.inf'_le d hi
  have hB : D i ≤ b := Finset.le_sup' D hi
  exact ⟨(ENNReal.coe_le_coe.mpr hA).trans_lt (hBand i t hu).1,
    (hBand i t hu).2.trans_le (ENNReal.coe_le_coe.mpr hB)⟩
