-- Prove2me | solution 1 for Noba2021.Bridges.initialLowerActualPrefix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:04:24.990407+00:00
-- url     : https://prove2.me/submissions/24565f15-46c0-4d38-8ffa-3b28d995daba

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_fd.hex_1d.Thm_Noba2021_Bridges_initialLowerReflectedRunningRegulator
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Theorems.hex_8e.hex_57.Thm_Noba2021_Bridges_oneSidedReflectionPrefix
import Theorems.hex_19.hex_41.Thm_Noba2021_Bridges_strictCrossingAnchorFacts
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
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
    ∀ t : ℝ, (t.toNNReal:WithTop ℝ≥0) < U →
      L t=0 ∧ R t=if t<0 then 0 else max 0 (S t.toNNReal-x) := by
  dsimp only
  intro hY hL0 hR0 hB hL hR
  let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
  let P (t : ℝ≥0) := -p t
  let S := LevyExtrema.SBA.runSup P
  let f (t : ℝ≥0) := max x (S t)+p t
  let U := firstAbove (fun t (_ : Unit) => f t) a ()
  have hP : IsCadlag P := by
    intro t
    obtain ⟨l,hl⟩ := (hp t).2
    exact ⟨(hp t).1.neg,⟨-l,hl.neg⟩⟩
  have hP0 : P 0=0 := by simp [P,h0]
  have HS := Noba2021.Bridges.runningSupForCadlag P hP hP0
  have hfc (t : ℝ≥0) : ContinuousWithinAt f (Ici t) t :=
    (continuousWithinAt_const.max (HS.2.2 t)).add (hp t).1
  have HU := Noba2021.Bridges.strictCrossingAnchorFacts f a hfc
  obtain ⟨hLc,hRc⟩ := Noba2021.Bridges.largerBandCanonicalMatch Y a hY L R hL0 hR0 hB hL hR
  have hIR := Noba2021.Bridges.initialLowerReflectedRunningRegulator p hp h0 x
  intro t ht
  change (t.toNNReal:WithTop ℝ≥0)<U at ht
  have hpre (s : ℝ) (hs : s≤t) : Y s+updR Y (fun _ => 0) s ≤ a := by
    change Y s+updR Y (fun _ => 0) s≤a
    rw [hIR]
    by_cases h : s<0
    · rw [show Y s=0 from if_pos h,if_pos h,add_zero]
      exact ha.le
    · rw [show Y s=x+p s.toNNReal from if_neg h,if_neg h]
      have hsu : (s.toNNReal:WithTop ℝ≥0)<U :=
        (WithTop.coe_le_coe.mpr (Real.toNNReal_mono hs)).trans_lt ht
      have hf : f s.toNNReal ≤ a := by
        rcases eq_or_lt_of_le (zero_le (a:=s.toNNReal)) with he|he
        · rw [← he]
          by_contra! h
          have HH := (hfc 0).tendsto.eventually (lt_mem_nhds h)
          have fin : (0:ℝ≥0) < s.toNNReal+1 := by positivity
          have hsmall : ∀ᶠ u in 𝓝[>] (0:ℝ≥0), a < f u := HH.filter_mono
            (nhdsWithin_mono _ Ioi_subset_Ici_self)
          have haz : (0:WithTop ℝ≥0) < U := by
            exact (show (0:WithTop ℝ≥0) ≤ (s.toNNReal:WithTop ℝ≥0) from WithTop.coe_le_coe.mpr zero_le).trans_lt hsu
          -- A strictly positive crossing cannot be deferred if f starts above the level.
          have hmin : ∀ᶠ u : ℝ≥0 in 𝓝[>] (0:ℝ≥0), (u:WithTop ℝ≥0)<U := by
            cases hu : U with
            | top => exact Eventually.of_forall (fun u => WithTop.coe_lt_top u)
            | coe r =>
              have htR : ((0:ℝ≥0):WithTop ℝ≥0)<(r:WithTop ℝ≥0) := by
                have H := haz
                rw [hu] at H
                simpa only [WithTop.coe_zero] using H
              have hr : 0<r := WithTop.coe_lt_coe.mp htR
              have hF : ∀ᶠ u : ℝ≥0 in 𝓝[>] (0:ℝ≥0), u<r :=
                mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)
              exact hF.mono (fun u hu => WithTop.coe_lt_coe.mpr hu)
          have Q : ∀ᶠ u : ℝ≥0 in 𝓝[>] (0:ℝ≥0), False := by
            filter_upwards [hsmall,hmin,self_mem_nhdsWithin] with u hu hur hu0
            exact hu.not_ge (HU.1 u hu0 hur)
          obtain ⟨_,hFalse⟩ := Q.exists
          exact hFalse
        · exact HU.1 _ he hsu
      change max x (S s.toNNReal)+p s.toNNReal≤a at hf
      change x+p s.toNNReal+max 0 (S s.toNNReal-x)≤a
      rcases le_or_gt (S s.toNNReal) x with h'|h'
      · rw [max_eq_left (sub_nonpos.mpr h'),add_zero,max_eq_left h'] at *
        exact hf
      · rw [max_eq_right (sub_nonneg.mpr h'.le),max_eq_right h'.le] at *
        linarith
  obtain ⟨h0L,hRR⟩ := (Noba2021.Bridges.oneSidedReflectionPrefix Y a t).1 hpre t le_rfl
  change L t=0 ∧ R t=_
  rw [congrFun hLc t,congrFun hRc t,h0L,hRR,hIR]
  exact ⟨rfl,rfl⟩
