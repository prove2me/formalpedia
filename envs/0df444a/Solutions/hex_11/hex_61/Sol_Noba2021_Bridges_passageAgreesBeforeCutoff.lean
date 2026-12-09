-- Prove2me | solution 1 for Noba2021.Bridges.passageAgreesBeforeCutoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:32:09.635031+00:00
-- url     : https://prove2.me/submissions/6bc2fcd6-45d4-4076-b4ed-9d30e697d00c

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Y Z : ℝ≥0 → ℝ) (a : ℝ) (s : WithTop ℝ≥0)
    (h : ∀ t : ℝ≥0, (t:WithTop ℝ≥0) < s → Y t = Z t)
    (hD : firstAbove (fun t (_ : Unit) => Y t) a () < s ∨ s = ⊤) :
    firstAbove (fun t (_ : Unit) => Z t) a () =
      firstAbove (fun t (_ : Unit) => Y t) a () := by
  let A (p : ℝ≥0 → ℝ) :=
    {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ a < p u ∧ t = (u:WithTop ℝ≥0)}
  change sInf (A Z) = sInf (A Y)
  rcases hD with hy | hs
  · have hy' : sInf (A Y) < s := hy
    apply le_antisymm
    · by_contra! hz
      have hh : sInf (A Y) < min s (sInf (A Z)) := lt_min hy' hz
      obtain ⟨_,⟨t,ht,htY,rfl⟩,htz⟩ := sInf_lt_iff.mp hh
      have htS : (t:WithTop ℝ≥0) < s := htz.trans_le (min_le_left _ _)
      have htZ : a < Z t := (h t htS) ▸ htY
      have h := sInf_le (show (t:WithTop ℝ≥0) ∈ A Z from ⟨t,ht,htZ,rfl⟩)
      exact h.not_gt (htz.trans_le (min_le_right _ _))
    · by_contra! hz
      obtain ⟨_,⟨t,ht,htZ,rfl⟩,htz⟩ := sInf_lt_iff.mp hz
      have htY : a < Y t := (h t (htz.trans hy')).symm ▸ htZ
      have h := sInf_le (show (t:WithTop ℝ≥0) ∈ A Y from ⟨t,ht,htY,rfl⟩)
      exact h.not_gt htz
  · congr 1
    ext t
    change (∃ u : ℝ≥0, 0 < u ∧ a < Z u ∧ t = (u:WithTop ℝ≥0)) ↔
      (∃ u : ℝ≥0, 0 < u ∧ a < Y u ∧ t = (u:WithTop ℝ≥0))
    have hh (u : ℝ≥0) : Y u = Z u := h u (hs.symm ▸ WithTop.coe_lt_top u)
    simp only [hh]
