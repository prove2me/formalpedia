-- Prove2me | solution 1 for Noba2021.Bridges.strictExitRestartAtPossibleOvershoot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:42:04.02837+00:00
-- url     : https://prove2.me/submissions/6d07a95c-ffc7-4416-a5bd-2c688903a7a9

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_db.hex_74.Thm_Noba2021_Bridges_strictPassageShiftAfterDelay
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (s : ℝ≥0) (a : ℝ)
    (hR : ContinuousWithinAt Y (Ici s) s)
    (hPre : ∀ t : ℝ≥0, 0<t → t<s → Y t≤a) :
    firstAbove (fun t (_ : Unit) => Y t) a () =
      (s : WithTop ℝ≥0) + firstAbove (fun t (_ : Unit) => Y (s+t)) a () := by
  classical
  by_cases hs : s=0
  · subst s
    simp
  let Z (t : ℝ≥0) := if t=0 then Y s else Y t
  have hZero : firstAbove (fun t (_ : Unit) => Z t) a ()=firstAbove (fun t (_ : Unit) => Y t) a () := by
    unfold firstAbove
    congr 1
    ext x
    constructor
    · rintro ⟨t,ht,ha,rfl⟩
      exact ⟨t,ht,by simpa [Z,ht.ne'] using ha,rfl⟩
    · rintro ⟨t,ht,ha,rfl⟩
      exact ⟨t,ht,by simpa [Z,ht.ne'] using ha,rfl⟩
  by_cases h : Y s≤a
  · have hBefore : ∀ t ≤ s, Z t≤a := by
      intro t ht
      by_cases h0 : t=0
      · simp [Z,h0,h]
      · by_cases ht' : t=s
        · simp [Z,ht',hs,h]
        · simpa [Z,h0] using hPre t (bot_lt_iff_ne_bot.mpr h0) (ht.lt_of_ne ht')
    have hAfter (u : ℝ≥0) : Z (s+u)=Y (s+u) := by
      have hh : s+u≠0 := (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hs) le_self_add).ne'
      simp [Z,hh]
    have H := Noba2021.Bridges.strictPassageShiftAfterDelay Z (fun t => Y (s+t)) s a hBefore hAfter
    rw [hZero] at H
    exact H
  · have hAbove : a<Y s := lt_of_not_ge h
    let A (p : ℝ≥0 → ℝ) :=
      {w : ℝ≥0∞ | ∃ t : ℝ≥0, 0<t ∧ a<p t ∧ w=(t:ℝ≥0∞)}
    have hu : sInf (A Y)=(s:ℝ≥0∞) := by
      apply le_antisymm (sInf_le (show (s:ℝ≥0∞)∈A Y from ⟨s,bot_lt_iff_ne_bot.mpr hs,hAbove,rfl⟩))
      apply le_sInf
      rintro _ ⟨t,ht,hY,rfl⟩
      exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun hts => (hPre t ht hts).not_gt hY))
    have hU : ∀ᶠ t : ℝ≥0 in 𝓝[>] (0:ℝ≥0), a < Y (s+t) := by
      have hShift : Tendsto (fun u : ℝ≥0 => s+u) (𝓝[>] (0:ℝ≥0)) (𝓝[Ici s] s) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_,Eventually.of_forall (fun u => mem_Ici.mpr (le_self_add : s ≤ s + u))⟩
        have hh : ContinuousAt (fun u : ℝ≥0 => s+u) 0 := (continuous_const.add continuous_id).continuousAt
        simpa only [add_zero] using hh.tendsto.mono_left nhdsWithin_le_nhds
      exact (hR.tendsto.comp hShift).eventually (lt_mem_nhds hAbove)
    have hv : sInf (A (fun t => Y (s+t)))=0 := by
      apply le_antisymm ?_ bot_le
      by_contra! h'
      obtain ⟨δ,hδ,hδt⟩ : ∃ δ : ℝ≥0, 0<δ ∧ (δ:ℝ≥0∞)<sInf (A (fun t => Y (s+t))) := by
        have h'0 : (0:ℝ≥0∞)<sInf (A (fun t => Y (s+t))) := h'
        cases hc : sInf (A (fun t => Y (s+t))) with
        | top => exact ⟨1,by norm_num,by simp [hc]⟩
        | coe r =>
          rw [hc] at h'0
          have hr : 0<r := WithTop.coe_lt_coe.mp h'0
          obtain ⟨v,hv,hv'⟩ := exists_between hr
          exact ⟨v,hv,WithTop.coe_lt_coe.mpr hv'⟩
      have hSmall : ∀ᶠ u in 𝓝[>] (0:ℝ≥0), u<δ :=
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)
      have hB : ∀ᶠ u in 𝓝[>] (0:ℝ≥0), 0<u := self_mem_nhdsWithin
      obtain ⟨t,ht,ha,htδ⟩ := (hB.and (hU.and hSmall)).exists
      have hs' := sInf_le (show (t:ℝ≥0∞)∈A (fun t => Y (s+t)) from ⟨t,ht,ha,rfl⟩)
      exact hs'.not_gt ((WithTop.coe_lt_coe.mpr htδ).trans hδt)
    change sInf (A Y)=(s:ℝ≥0∞)+sInf (A (fun t => Y (s+t)))
    rw [hu,hv,add_zero]
