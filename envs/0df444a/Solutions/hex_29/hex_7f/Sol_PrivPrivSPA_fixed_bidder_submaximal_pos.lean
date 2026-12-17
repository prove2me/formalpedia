-- Prove2me | solution 1 for PrivPrivSPA.fixed_bidder_submaximal_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:10:48.768625+00:00
-- url     : https://prove2.me/submissions/f14b3a77-da14-40f2-aa60-80eb5f43801e

import Definitions.hex_33.hex_12.Def_PrivPrivSPA_Prior
open PrivPrivSPA MeasureTheory
theorem solution {N : ℕ} (P : SymPrior N)
    (hP : ∃ v ∈ P.pmf.support, ∃ i j, v i ≠ v j) (i : Fin N) :
    P.law {v | v i < maxv v} ≠ 0 := by
  obtain ⟨v, hv, k, l, hkl⟩ := hP
  obtain ⟨k, l, hlt⟩ : ∃ k l, v k < v l := by
    rcases lt_or_gt_of_ne hkl with h | h
    · exact ⟨k, l, h⟩
    · exact ⟨l, k, h⟩
  let e := Equiv.swap i k
  let w := v ∘ e
  have hw : P.pmf w ≠ 0 := by
    rw [show P.pmf w = P.pmf v from P.symm e v]
    exact hv
  have hwlt : w i < maxv w := by
    have h := le_ciSup (Finite.bddAbove_range w) (e.symm l)
    have hl : w (e.symm l) = v l := by simp [w]
    have hk : w i = v k := by simp [w,e]
    rw [hl] at h
    rw [hk]
    exact hlt.trans_le h
  intro hz
  have hs : P.law {w} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hwlt) hz
  exact hw ((P.pmf.toMeasure_apply_singleton w (measurableSet_singleton w)).symm.trans hs)
