-- Prove2me | solution 1 for Noba2021.Bridges.initialUpperContact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:08:01.299311+00:00
-- url     : https://prove2.me/submissions/a9495f96-6b6b-4a2a-b0fd-28a3bc350d0a

import Theorems.hex_15.hex_5a.Thm_Noba2021_Bridges_initialLowerActualPrefix
import Theorems.hex_8d.hex_8b.Thm_Noba2021_Bridges_runningSupUnchangedAtDrawdown
import Theorems.hex_6c.hex_c6.Thm_Noba2021_Bridges_stieltjesPostJumpClip
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0)
    (x a : ℝ) (ha : 0 < a) (L R : StieltjesFunction ℝ) :
    let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
    let S := LevyExtrema.SBA.runSup (fun u => -p u)
    let f (t : ℝ≥0) := max x (S t)+p t
    let U := firstAbove (fun t (_ : Unit) => f t) a ()
    PathHyp Y a →
    (∀ t<0, L t=0) → (∀ t<0, R t=0) →
    (∀ t, Y t-L t+R t ∈ Icc 0 a) →
    L.measure {t | Y t-L t+R t<a}=0 →
    R.measure {t | 0<Y t-L t+R t}=0 →
    ∀ t : ℝ≥0, U = (t:WithTop ℝ≥0) →
      Y t-L t+R t=a ∧ R t=leftLim R (t:ℝ) := by
  dsimp only
  intro hY hL0 hR0 hB hL hR t hτ
  let Y (v : ℝ) := if v<0 then 0 else x+p v.toNNReal
  let P (v : ℝ≥0) := -p v
  let S := LevyExtrema.SBA.runSup P
  let f (v : ℝ≥0) := max x (S v)+p v
  let U := firstAbove (fun v (_ : Unit) => f v) a ()
  have hP : IsCadlag P := by
    intro u; obtain ⟨l,hl⟩ := (hp u).2
    exact ⟨(hp u).1.neg,⟨-l,hl.neg⟩⟩
  have hP0 : P 0=0 := by simp [P,h0]
  have HS := Noba2021.Bridges.runningSupForCadlag P hP hP0
  have hfc (v : ℝ≥0) : ContinuousWithinAt f (Ici v) v :=
    (continuousWithinAt_const.max (HS.2.2 v)).add (hp v).1
  have hft : a ≤ f t :=
    (Noba2021.Bridges.strictCrossingAnchorFacts f a hfc).2.2 t hτ
  have hpre := Noba2021.Bridges.initialLowerActualPrefix p hp h0 x a ha L R
    hY hL0 hR0 hB hL hR
  change U = (t:WithTop ℝ≥0) at hτ
  have HP (u : ℝ) (hu : u < (t:ℝ)) : L u=0 := by
    rcases lt_or_ge u 0 with h|h
    · exact hL0 u h
    · have hh : u.toNNReal<t := by
        have H' := Real.coe_toNNReal u h
        exact_mod_cast (H'.symm ▸ hu)
      have H : (u.toNNReal:WithTop ℝ≥0) < U := by rw [hτ]; exact WithTop.coe_lt_coe.mpr hh
      exact (hpre u H).1
  have hLpre : leftLim L (t:ℝ)=0 := by
    apply tendsto_nhds_unique (L.mono.tendsto_leftLim _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (HP u hu).symm
  have hYt : Y t=x+p t := by unfold Y; rw [if_neg t.coe_nonneg.not_gt,Real.toNNReal_coe]
  have hRpre : leftLim R (t:ℝ)=max 0 (S t-x) := by
    rcases eq_or_lt_of_le (zero_le (a:=t)) with ht|ht
    · have hS0 : S 0=0 := by unfold S LevyExtrema.SBA.runSup; rw [Icc_self,image_singleton,csSup_singleton,hP0]
      rw [← ht,hS0]
      have h' : a ≤ max x 0 := by simpa [f,← ht,h0,hS0] using hft
      have hx : 0 ≤ x := by
        by_contra! h
        rw [max_eq_right h.le] at h'
        exact ha.not_ge h'
      rw [max_eq_left (sub_nonpos.mpr hx)]
      apply tendsto_nhds_unique (R.mono.tendsto_leftLim 0)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hR0 u hu).symm
    · have ht' : (0:ℝ)<t := by exact_mod_cast ht
      letI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
      have hS : Tendsto (fun u : ℝ≥0 => max 0 (S u-x)) (𝓝[<]t)
          (𝓝 (max 0 (S t-x))) := by
        rcases le_or_gt (S t) x with h|h
        · rw [max_eq_left (sub_nonpos.mpr h)]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u hu
          exact (max_eq_left (sub_nonpos.mpr ((HS.1 hu.le).trans h))).symm
        · have hv : P t<S t := by
            change a ≤ max x (S t)+p t at hft
            rw [max_eq_right h.le] at hft
            change -p t<S t
            linarith
          have HH := HS.1.tendsto_leftLim t
          rw [Noba2021.Bridges.runningSupUnchangedAtDrawdown P hP hP0 t ht hv] at HH
          exact tendsto_const_nhds.max (HH.sub_const x)
      have hr : Tendsto Real.toNNReal (𝓝[<](t:ℝ)) (𝓝[<]t) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · have hh := continuous_real_toNNReal.tendsto (t:ℝ)
          rw [Real.toNNReal_coe] at hh
          exact hh.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with u hu
          have H := (Real.toNNReal_lt_toNNReal_iff ht').mpr hu
          exact mem_Iio.mpr (by simpa only [Real.toNNReal_coe] using H)
      apply tendsto_nhds_unique (R.mono.tendsto_leftLim _)
      refine (hS.comp hr).congr' ?_
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht')] with u hu hu'
      have hh : u.toNNReal<t := by
        simpa only [Real.toNNReal_coe] using (Real.toNNReal_lt_toNNReal_iff ht').mpr hu
      have H' : (u.toNNReal:WithTop ℝ≥0)<U := by rw [hτ]; exact WithTop.coe_lt_coe.mpr hh
      have H := (hpre u H').2
      change max 0 (S u.toNNReal-x)=R u
      exact (if_neg hu'.not_gt).symm.trans H.symm
  have hz : a ≤ Y t-leftLim L (t:ℝ)+leftLim R (t:ℝ) := by
    rw [hYt,hLpre,hRpre,sub_zero]
    change a ≤ max x (S t)+p t at hft
    rcases le_or_gt (S t) x with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),add_zero]
      rw [max_eq_left h] at hft
      exact hft
    · rw [max_eq_right (sub_nonneg.mpr h.le)]
      rw [max_eq_right h.le] at hft
      linarith
  obtain ⟨_,hR',hB'⟩ := Noba2021.Bridges.stieltjesPostJumpClip Y L R a t ha hB hL hR
  change R t-leftLim R (t:ℝ)=max 0 (-(Y t-leftLim L (t:ℝ)+leftLim R (t:ℝ))) at hR'
  change Y t-L t+R t=min a (max 0 (Y t-leftLim L (t:ℝ)+leftLim R (t:ℝ))) at hB'
  have hZ0 : -(Y t-leftLim L (t:ℝ)+leftLim R (t:ℝ)) ≤ (0:ℝ) := by linarith
  rw [max_eq_left hZ0] at hR'
  rw [max_eq_right (ha.le.trans hz),min_eq_left hz] at hB'
  exact ⟨hB',sub_eq_zero.mp hR'⟩
