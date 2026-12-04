-- Prove2me | solution 1 for sourceJointRuinProbabilityAsKilledLevyTailOccupationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:14:26.746503+00:00
-- url     : https://prove2.me/submissions/abd7ce52-9c14-4d82-a7ef-7580f2b601f2

import Mathlib
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_0a.hex_77.Thm_strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Mathlib.Tactic.Linarith
import Theorems.hex_57.hex_92.Thm_quintupleJumpLawAsPrePassageOccupationV1
import Theorems.hex_4b.hex_76.Thm_Kyprianou_Ch02_cadlagNNRealDiscontinuitiesCountableV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_62.hex_b2.Thm_Kyprianou_Ch06_strictUpperEntranceAEMeasurable
open MeasureTheory Set Filter Kyprianou.Ch08
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal NNReal
open Kyprianou.Ch06 Kyprianou.Ch07 Classical
open scoped Topology

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Ω → ℝ) (b : ℝ) (s : NNReal) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b s Pi)
    (hL : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (x a z : ℝ) (hx : 0 < x) (ha : 0 < a) (hz : 0 < z) :
    P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w ∧
          a < Kyprianou.Ch05.passageOvershoot X (fun _ => ⊤) x w ∧
          z < -Xleft (Kyprianou.Ch05.passageFiniteTime X (fun _ => ⊤) x w) w} =
    (∫⁻ w, ∫⁻ u : ℝ in Ioi 0,
      if ((Real.toNNReal u : NNReal) : WithTop NNReal) < firstEntranceTime X 0 (Ioi x) w ∧
          x+z < x-X u.toNNReal w then Pi (Ioi (x-X u.toNNReal w+a)) else 0 ∂volume ∂P) := by
  classical
  have ruinThresholdRectangleEqualsKilledOccupationIntegrandV1
      (f : NNReal → ℝ) (x a b : ℝ) (Pi : Measure ℝ)
      (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (h0 : f 0 = 0)
      (t : NNReal) (ht : 0 < t) (hB : BddAbove {z : ℝ | ∃ r : NNReal, r < t ∧ z = f r})
      (tau : WithTop NNReal)
      (hTau : tau = sInf {z : WithTop NNReal | ∃ r : NNReal, 0 < r ∧ (r : WithTop NNReal) = z ∧ x < f r})
      (hn : (t : WithTop NNReal) ≠ tau) :
      let M := sSup {z : ℝ | ∃ r : NNReal, r < t ∧ z = f r}
      (if 0 ≤ M ∧ M ≤ x ∧ 0 ≤ M-f t ∧ x-M ∈ Icc 0 x ∧
            x-M+(M-f t) ∈ Ioi (x+b) then
          Pi {z : ℝ | 0 < z-(x-M+(M-f t)) ∧ z-(x-M+(M-f t)) ∈ Ioi a} else 0) =
      (if (t : WithTop NNReal) < tau ∧ x+b < x-f t then
          Pi (Ioi (x-f t+a)) else 0) := by
    dsimp only
    let S := {z : ℝ | ∃ r : NNReal, r<t ∧ z=f r}
    let M := sSup S
    have h0m : 0 ∈ S := ⟨0,ht,h0.symm⟩
    have hMp : 0 ≤ M := le_csSup hB h0m
    have hh : M ≤ x ↔ (t : WithTop NNReal) < tau := by
      constructor
      · intro h
        apply lt_of_le_of_ne _ hn
        rw [hTau]
        apply le_sInf
        rintro z ⟨r,hr,rfl,hxr⟩
        change (t : WithTop NNReal) ≤ (r : WithTop NNReal)
        apply WithTop.coe_le_coe.mpr
        by_contra! hrt
        exact (not_lt_of_ge ((le_csSup hB (show f r ∈ S from ⟨r,hrt,rfl⟩)).trans h)) hxr
      · intro h
        apply csSup_le ⟨0,h0m⟩
        rintro z ⟨r,hr,rfl⟩
        by_contra! hz
        have hrp : 0 < r := by
          by_contra! he
          have h': r = 0 := le_antisymm he zero_le
          rw [h',h0] at hz
          linarith
        have hlt : tau ≤ (r : WithTop NNReal) := by
          rw [hTau]
          exact sInf_le ⟨r,hrp,rfl,hz⟩
        exact (not_lt_of_ge (h.trans_le hlt).le) (WithTop.coe_lt_coe.mpr hr)
    have hEq : x-M+(M-f t)=x-f t := by ring
    change (if 0 ≤ M ∧ M ≤ x ∧ 0 ≤ M-f t ∧ x-M ∈ Icc 0 x ∧ x-M+(M-f t) ∈ Ioi (x+b) then _ else _) = _
    rw [hEq]
    have hc : (0 ≤ M ∧ M ≤ x ∧ 0 ≤ M-f t ∧ x-M ∈ Icc 0 x ∧ x-f t ∈ Ioi (x+b))
        ↔ ((t : WithTop NNReal) < tau ∧ x+b < x-f t) := by
      constructor
      · rintro ⟨_,hm,_,_,hz⟩
        exact ⟨hh.mp hm,hz⟩
      · rintro ⟨h,hz⟩
        have hm := hh.mpr h
        exact ⟨hMp,hm,by linarith,⟨by linarith,by linarith⟩,hz⟩
    simp only [hc]
    split_ifs
    · congr 1
      ext z
      change 0 < z-(x-f t) ∧ a < z-(x-f t) ↔ x-f t+a < z
      constructor
      · intro h; linarith [h.2]
      · intro h; constructor <;> linarith
    · rfl

  have heavyRuinJointQuintupleRectangleEventV1
      {W : Type} [MeasurableSpace W] (P : Measure W)
      (X Xleft : NNReal → W → Real) (x alpha u v : Real)
      (hx : 0 < x) (ha : 0 < alpha) (hu : 0 < u)
      (hZero : ∀ᵐ w ∂P, X 0 w = 0) :
      let lifetime : W → WithTop NNReal := fun _ => ⊤
      P {w | Kyprianou.Ch05.PassageFinite X lifetime x w ∧
            u < Kyprianou.Ch05.passageOvershoot X lifetime x w / (x/alpha) ∧
            v < (-Xleft (Kyprianou.Ch05.passageFiniteTime X lifetime x w) w) / (x/alpha)} =
      P {w | let tau := Kyprianou.Ch05.passageFiniteTime X lifetime x w
            let g := lastMaximumContactBeforeUpcrossing X x w
            let high := maximumBeforeUpcrossing X x w
            Kyprianou.Ch05.PassageFinite X lifetime x w ∧
            tau-g ∈ (univ : Set NNReal) ∧ g ∈ (univ : Set NNReal) ∧
            X tau w-x ∈ Ioi (u*(x/alpha)) ∧ x-Xleft tau w ∈ Ioi (x+v*(x/alpha)) ∧
            x-high ∈ Icc (0:Real) x} := by
    dsimp only
    let death : W → WithTop NNReal := fun _ => ⊤
    have hd : 0 < x/alpha := div_pos hx ha
    have hU : 0 < u*(x/alpha) := mul_pos hu hd
    apply measure_congr
    filter_upwards [hZero] with w hw
    let t := Kyprianou.Ch05.passageFiniteTime X death x w
    let g := lastMaximumContactBeforeUpcrossing X x w
    let h := sSup {z : Real | ∃ r : NNReal, r < t ∧ z = X r w}
    change (Kyprianou.Ch05.PassageFinite X death x w ∧
        u < (X t w-x)/(x/alpha) ∧ v < (-Xleft t w)/(x/alpha)) =
      (Kyprianou.Ch05.PassageFinite X death x w ∧
        t-g ∈ (univ : Set NNReal) ∧ g ∈ (univ : Set NNReal) ∧
        X t w-x ∈ Ioi (u*(x/alpha)) ∧ x-Xleft t w ∈ Ioi (x+v*(x/alpha)) ∧
        x-h ∈ Icc (0:Real) x)
    apply propext
    constructor
    · rintro ⟨hf,hou,hov⟩
      have hu' : u*(x/alpha) < X t w-x := (lt_div_iff₀ hd).mp hou
      have hv' : v*(x/alpha) < -Xleft t w := (lt_div_iff₀ hd).mp hov
      have hXt : x < X t w := sub_pos.mp (hU.trans hu')
      have hX0 : X 0 w ≤ x := hw.symm ▸ hx.le
      obtain ⟨ht,_,hPre⟩ := (strictUpcrossingPositiveOvershootSelectsUniqueTimeV1 X w x hX0 t).1
        ⟨hf,rfl,hXt⟩
      have hBound : BddAbove {z : Real | ∃ r : NNReal, r < t ∧ z = X r w} :=
        ⟨x,by rintro _ ⟨r,hr,rfl⟩; exact hPre r hr⟩
      have hz : 0 ≤ h := by
        have he := le_csSup hBound (show X 0 w ∈ {z : Real | ∃ r : NNReal, r < t ∧ z = X r w}
          from ⟨0,ht,rfl⟩)
        simpa [hw] using he
      have hhx : h ≤ x := csSup_le ⟨X 0 w,0,ht,rfl⟩ (by rintro _ ⟨r,hr,rfl⟩; exact hPre r hr)
      exact ⟨hf,trivial,trivial,hu',by change x+v*(x/alpha)<x-Xleft t w; linarith,
        ⟨sub_nonneg.mpr hhx,by linarith⟩⟩
    · rintro ⟨hf,_,_,hou,hov,_⟩
      refine ⟨hf,(lt_div_iff₀ hd).mpr hou,(lt_div_iff₀ hd).mpr ?_⟩
      change x+v*(x/alpha)<x-Xleft t w at hov
      linarith

  classical
  have hEv := heavyRuinJointQuintupleRectangleEventV1 P X Xleft x x a z hx hx ha hX.2.1
  dsimp only at hEv
  simp only [div_self hx.ne',div_one,mul_one] at hEv
  rw [hEv,quintupleJumpLawAsPrePassageOccupationV1 P X Xleft b s Pi hX hT hL x hx
    univ univ (Ioi a) (Ioi (x+z)) (Icc 0 x) MeasurableSet.univ MeasurableSet.univ
    measurableSet_Ioi measurableSet_Ioi measurableSet_Icc (fun _ h => ha.trans h)
    (fun _ h => (add_pos hx hz).le.trans h.le) (fun _ h => h)]
  apply lintegral_congr_ae
  filter_upwards [hX.2.1,hX.2.2.2.2,hL] with w h0 hpath hleft
  let f : NNReal → ℝ := fun t => X t w
  let tau := firstEntranceTime X 0 (Ioi x) w
  have hr (t : NNReal) : Tendsto f (𝓝[≥] t) (𝓝 (f t)) := (hpath t).1
  have hl (t : NNReal) : ∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l) := by
    rcases (hpath t).2 with rfl | h
    · exact ⟨0,by simp⟩
    · exact h
  let S := {t : NNReal | ¬ ContinuousAt f t}
  have hS : S.Countable := Kyprianou.Ch02.cadlagNNRealDiscontinuitiesCountableV1 f hr (fun t _ => hl t)
  let bad : Set ℝ := ((fun t : NNReal => (t:ℝ)) '' S) ∪ {((tau.untopD 0 : NNReal):ℝ)}
  have hbad : bad.Countable := (hS.image _).union (countable_singleton _)
  have good : ∀ᵐ u : ℝ ∂volume, u ∉ bad := by
    apply ae_iff.mpr
    simpa only [not_not,Set.setOf_mem_eq] using hbad.measure_zero (volume : Measure ℝ)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae good] with u hup hg
  have hup' : 0 < u := hup
  let t := u.toNNReal
  have hcoe : (t:ℝ)=u := Real.coe_toNNReal _ hup'.le
  have ht : 0 < t := Real.toNNReal_pos.mpr hup'
  have hct : ContinuousAt f t := by
    by_contra hc
    exact hg (Or.inl ⟨t,hc,hcoe⟩)
  have hne : (t : WithTop NNReal) ≠ tau := by
    intro he
    apply hg
    right
    simp only [mem_singleton_iff,← he]
    change u = (t : ℝ)
    exact hcoe.symm
  letI : NeBot (𝓝[<] t) := nhdsWithin_Iio_neBot' ⟨0,ht⟩ le_rfl
  have hLt : Xleft t w = f t := tendsto_nhds_unique (hleft t ht) hct.continuousWithinAt
  have hBound : BddAbove {y : ℝ | ∃ r : NNReal, r<t ∧ y=f r} := by
    obtain ⟨C,hC⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f hr hl t
    refine ⟨C,?_⟩
    rintro _ ⟨r,hrt,rfl⟩
    exact hC ⟨⟨r,⟨zero_le,hrt.le⟩⟩,rfl⟩
  have hTau : tau = sInf {k : WithTop NNReal | ∃ r : NNReal, 0 < r ∧ ↑r=k ∧ x < f r} := by
    apply congrArg sInf
    ext k
    constructor
    · rintro ⟨r,⟨hr,hi⟩,rfl⟩
      exact ⟨r,hr,rfl,by simpa only [zero_add,mem_Ioi] using hi⟩
    · rintro ⟨r,hr,rfl,hi⟩
      exact ⟨r,⟨hr,by simpa only [zero_add,mem_Ioi] using hi⟩,rfl⟩
  have hm := ruinThresholdRectangleEqualsKilledOccupationIntegrandV1 f x a z Pi hx ha hz h0 t ht hBound tau hTau hne
  dsimp only
  simp only [mem_univ,true_and]
  change Xleft u.toNNReal w = X u.toNNReal w at hLt
  rw [hLt]
  exact hm
