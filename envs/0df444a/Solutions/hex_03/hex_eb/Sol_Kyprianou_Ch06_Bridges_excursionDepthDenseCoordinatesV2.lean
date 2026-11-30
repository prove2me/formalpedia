-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.excursionDepthDenseCoordinatesV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:51:48.209688+00:00
-- url     : https://prove2.me/submissions/cdc38560-a575-4470-9237-7fded50b623b

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Depth of a right-continuous stopped path is determined by its
countably many dense interior coordinates, also for infinite lifetime. -/
theorem solution (f : NNReal → Real) (life : WithTop NNReal)
    (q : Nat → NNReal) (hq : Dense (range q))
    (hRC : ∀ t, ContinuousWithinAt f (Ici t) t) :
    (⨆ r : {r : NNReal // 0 < r ∧ (r : WithTop NNReal) < life},
      ENNReal.ofReal (-f r.val)) =
      ⨆ k : Nat, if 0 < q k ∧ (q k : WithTop NNReal) < life
        then ENNReal.ofReal (-f (q k)) else 0 := by
  let H := ⨆ k : Nat, if 0 < q k ∧ (q k : WithTop NNReal) < life
    then ENNReal.ofReal (-f (q k)) else 0
  apply le_antisymm
  · apply iSup_le
    rintro ⟨r, hr⟩
    by_contra! hn
    have hpos : 0 < -f r := by
      by_contra! h
      rw [ENNReal.ofReal_eq_zero.mpr h] at hn
      exact not_lt_of_ge zero_le hn
    have hfin : H ≠ ⊤ := ne_of_lt (hn.trans_le le_top)
    have hlt : H.toReal < -f r := by
      rw [← ENNReal.toReal_ofReal hpos.le]
      exact ENNReal.toReal_strict_mono (by simp) hn
    obtain ⟨delta, hd, hdelta⟩ := Metric.continuousWithinAt_iff.mp
      (hRC r) (-f r - H.toReal) (sub_pos.mpr hlt)
    obtain ⟨u, hru, hul⟩ : ∃ u : NNReal, r < u ∧
        (u : WithTop NNReal) < life := by
      by_cases hl : life = ⊤
      · exact ⟨r+1, lt_add_of_pos_right _ zero_lt_one, by rw [hl]; exact WithTop.coe_lt_top (r+1)⟩
      · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hl
        have hr' : (r : WithTop NNReal) < (v : WithTop NNReal) := by rw [hv]; exact hr.2
        have hrv := WithTop.coe_lt_coe.mp hr'
        obtain ⟨u, hru, huv⟩ := exists_between hrv
        exact ⟨u, hru, by rw [← hv]; exact WithTop.coe_lt_coe.mpr huv⟩
    have hrmin : r < min u (r+delta.toNNReal) :=
      lt_min hru (lt_add_of_pos_right _ (Real.toNNReal_pos.mpr hd))
    obtain ⟨v, ⟨k,rfl⟩, hrk, hku⟩ := hq.exists_between hrmin
    have hk : 0 < q k ∧ (q k : WithTop NNReal) < life :=
      ⟨hr.1.trans hrk, (WithTop.coe_lt_coe.mpr
        (hku.trans_le (min_le_left _ _))).trans hul⟩
    have hdist : dist (q k) r < delta := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hrk.le))]
      have h : (q k : Real) < (r : Real) + (delta.toNNReal : Real) := by
        exact_mod_cast (hku.trans_le (min_le_right _ _))
      rw [Real.coe_toNNReal _ hd.le] at h
      linarith
    have hc := hdelta (show q k ∈ Ici r from hrk.le) hdist
    rw [Real.dist_eq, abs_lt] at hc
    have hval : H.toReal < -f (q k) := by linarith [hc.2]
    have hle := le_iSup (fun j : Nat => if 0 < q j ∧
      (q j : WithTop NNReal) < life then ENNReal.ofReal (-f (q j)) else 0) k
    rw [if_pos hk] at hle
    have hle' : -f (q k) ≤ H.toReal := by
      rw [← ENNReal.toReal_ofReal (le_trans ENNReal.toReal_nonneg hval.le)]
      exact ENNReal.toReal_mono hfin hle
    exact (not_lt_of_ge hle') hval
  · apply iSup_le
    intro k
    split
    · rename_i hk
      exact le_iSup (fun r : {r : NNReal // 0 < r ∧ (r : WithTop NNReal) < life} =>
        ENNReal.ofReal (-f r.val)) ⟨q k,hk⟩
    · exact zero_le
