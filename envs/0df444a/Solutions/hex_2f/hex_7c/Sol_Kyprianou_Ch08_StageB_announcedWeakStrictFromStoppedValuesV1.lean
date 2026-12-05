-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.announcedWeakStrictFromStoppedValuesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:45:02.430623+00:00
-- url     : https://prove2.me/submissions/cf42bef6-07d5-4a43-b17a-6298a002d738

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ) (a : ℝ) (b : ℕ → ℝ)
    (hba : ∀ n, b n < a) (hblim : Tendsto b atTop (𝓝 a)) :
    let X := fun (s : ℝ≥0) (_ : Unit) => f s
    let L := fun n => tauPlus X (b n) ()
    let T := ⨆ n, L n
    (∀ s : ℝ≥0, ∀ tn : ℕ → ℝ≥0, T = (s : WithTop ℝ≥0) →
      (∀ n, L n = (tn n : WithTop ℝ≥0)) →
      Tendsto (fun n => f (tn n)) atTop (𝓝 (f s))) →
    (∀ (n : ℕ) (t : ℝ≥0), L n = (t : WithTop ℝ≥0) → b n ≤ f t) →
    (∀ s : ℝ≥0, T = (s : WithTop ℝ≥0) → a ≤ f s →
      ∀ v > s, ∃ u : ℝ≥0, s < u ∧ u < v ∧ a < f u) →
    tauWeakAbove X a () = tauPlus X a () := by
  dsimp only
  let X := fun (s : ℝ≥0) (_ : Unit) => f s
  let L := fun n => tauPlus X (b n) ()
  let T := ⨆ n, L n
  intro hLim hContact hGerm
  have hTW : T ≤ tauWeakAbove X a () := by
    apply iSup_le
    intro n
    apply le_sInf
    rintro _ ⟨t, ht, rfl, h⟩
    exact sInf_le ⟨t, ht, rfl, (hba n).trans_le h⟩
  have hWS : tauWeakAbove X a () ≤ tauPlus X a () := by
    apply le_sInf
    rintro _ ⟨t, ht, rfl, h⟩
    exact sInf_le ⟨t, ht, rfl, h.le⟩
  suffices hST : tauPlus X a () ≤ T by
    exact le_antisymm hWS (hST.trans hTW)
  cases hT : T with
  | top => exact le_top
  | coe s =>
    have htne : T ≠ ⊤ := by rw [hT]; exact WithTop.coe_ne_top
    have hne (n : ℕ) : L n ≠ ⊤ := ne_top_of_le_ne_top htne (le_iSup L n)
    have hExists (n : ℕ) : ∃ t : ℝ≥0, L n = (t : WithTop ℝ≥0) := by
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hne n)
      exact ⟨t, ht.symm⟩
    choose tn htn using hExists
    have hc := le_of_tendsto_of_tendsto' hblim (hLim s tn hT htn) (fun n => hContact n (tn n) (htn n))
    by_contra h
    obtain ⟨v, hsv, hvs⟩ := exists_between (lt_of_not_ge h)
    cases v with
    | top => exact (not_lt_of_ge le_top hvs).elim
    | coe v =>
      obtain ⟨u, hsu, huv, hua⟩ := hGerm s hT hc v (WithTop.coe_lt_coe.mp hsv)
      have hs : tauPlus X a () ≤ (u : WithTop ℝ≥0) :=
        sInf_le ⟨u, lt_of_le_of_lt zero_le hsu, rfl, hua⟩
      exact (not_lt_of_ge hs) ((WithTop.coe_lt_coe.mpr huv).trans hvs)
