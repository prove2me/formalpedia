-- Prove2me | solution 1 for irregularAdmissibleMaximumClocksCannotCreepV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:56:39.380403+00:00
-- url     : https://prove2.me/submissions/9507b9ba-65f0-433f-9268-b770c1753754

import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Tactic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open Set Filter Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

private theorem firstStrictPassageContactGeometryV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω)
    (y : ℝ) (t : NNReal)
    (h0 : X 0 w ≤ y)
    (hR : ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (ht : strictUpcrossing X (fun _ => ⊤) y w = (t : WithTop NNReal)) :
    (∀ u < t, X u w ≤ y) ∧ (∀ u > t, ∃ s ∈ Ico t u, y < X s w) ∧
      y ≤ X t w ∧ X t w = runningMaximum X t w := by
  classical
  let C : Set (WithTop NNReal) := (fun r : NNReal => (r : WithTop NNReal)) ''
    {r | 0 < r ∧ (r : WithTop NNReal) < ⊤ ∧ y < X r w}
  change sInf C = (t : WithTop NNReal) at ht
  have hpre : ∀ u < t, X u w ≤ y := by
    intro u hu
    by_contra! hx
    have hp : 0 < u := pos_of_ne_zero (fun e => (not_lt_of_ge (e ▸ h0)) hx)
    have hh : sInf C ≤ (u : WithTop NNReal) := sInf_le ⟨u,⟨hp,WithTop.coe_lt_top _,hx⟩,rfl⟩
    exact hu.not_ge (WithTop.coe_le_coe.mp (by simpa only [ht] using hh))
  have hnear : ∀ u > t, ∃ s ∈ Ico t u, y < X s w := by
    intro u hu
    have hh : sInf C < (u : WithTop NNReal) := by simpa only [ht] using (WithTop.coe_lt_coe.mpr hu)
    obtain ⟨_,⟨s,⟨_,_,hx⟩,rfl⟩,hs⟩ := sInf_lt_iff.mp hh
    exact ⟨s,⟨le_of_not_gt fun h => (hpre s h).not_gt hx,WithTop.coe_lt_coe.mp hs⟩,hx⟩
  have hval : y ≤ X t w := by
    by_contra! hbad
    have he : {u : NNReal | X u w < y} ∈ 𝓝[Ici t] t :=
      hR.eventually (Iio_mem_nhds hbad)
    obtain ⟨U,hU,hUS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
    obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp hU
    let δ : NNReal := ⟨ε/2, by positivity⟩
    have hδ : 0 < δ := by change 0 < ε/2; positivity
    obtain ⟨s,hs,hx⟩ := hnear (t+δ) (lt_add_of_pos_right t hδ)
    have hd : dist s t < ε := by
      change |(s : ℝ) - (t : ℝ)| < ε
      have hst : (t : ℝ) ≤ s := by exact_mod_cast hs.1
      rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      have hh := (show (s : ℝ) < ((t+δ : NNReal) : ℝ) by exact_mod_cast hs.2)
      push_cast at hh
      change (s : ℝ) < (t : ℝ) + ε/2 at hh
      linarith
    exact hx.not_gt (hUS ⟨hεU hd,hs.1⟩)
  refine ⟨hpre,hnear,hval,?_⟩
  have hu : ∀ u ≤ t, X u w ≤ X t w := by
    intro u h
    obtain hh | rfl := h.lt_or_eq
    · exact (hpre u hh).trans hval
    · rfl
  unfold runningMaximum
  have hmem : X t w ∈ (fun u => X u w) '' Icc 0 t := ⟨t,Set.mem_Icc.mpr ⟨(show (0:NNReal) ≤ t from bot_le),le_rfl⟩,rfl⟩
  have hB : BddAbove ((fun u => X u w) '' Icc 0 t) := ⟨_,by rintro _ ⟨u,hu',rfl⟩; exact hu u hu'.2⟩
  exact le_antisymm (le_csSup hB hmem)
    (csSup_le ⟨_,hmem⟩ (by rintro _ ⟨u,hu',rfl⟩; exact hu u hu'.2))

theorem exactCreepingHasImmediatelyLaterMaximumContactsV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω)
    (x : ℝ) (t : NNReal)
    (h0 : X 0 w ≤ x)
    (hR : ∀ s, ContinuousWithinAt (fun u => X u w) (Ici s) s)
    (ht : strictUpcrossing X (fun _ => ⊤) x w = (t : WithTop NNReal))
    (hxt : X t w = x) :
    ∀ u > t, ∃ s ∈ Ioo t u, s ∈ MaximumContactTimes X w := by
  intro u hu
  obtain ⟨hpre,hnear,_⟩ := firstStrictPassageContactGeometryV1 X w x t h0 (hR t) ht
  obtain ⟨s,hs,hxs⟩ := hnear u hu
  let y := (x + X s w) / 2
  have hxy : x < y := by dsimp [y]; linarith
  have hys : y < X s w := by dsimp [y]; linarith
  have hs0 : 0 < s := pos_of_ne_zero (fun e => (not_lt_of_ge (e ▸ h0)) hxs)
  let T := strictUpcrossing X (fun _ => ⊤) y w
  have hTs : T ≤ (s : WithTop NNReal) := sInf_le ⟨s,⟨hs0,WithTop.coe_lt_top _,hys⟩,rfl⟩
  obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hTs)
  obtain ⟨_,_,hyv,hcontact⟩ :=
    firstStrictPassageContactGeometryV1 X w y v (h0.trans hxy.le) (hR v) hv.symm
  have htv : t < v := by
    by_contra! h
    rcases h.lt_or_eq with hlt | he
    · exact hxy.not_ge (hyv.trans (hpre v hlt))
    · exact hxy.not_ge (hyv.trans_eq (he ▸ hxt))
  exact ⟨v,⟨htv,(WithTop.coe_le_coe.mp (hv ▸ hTs)).trans_lt hs.2⟩,hcontact⟩

open MeasureTheory
open scoped ENNReal

theorem locallyFiniteMaximumContactsExcludeCreepingV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hF : ∀ᵐ w ∂P, ∀ u : NNReal,
      ({s : NNReal | 0 < s ∧ s ≤ u ∧ s ∈ MaximumContactTimes X w} : Set NNReal).Finite)
    (x : ℝ) (hx : 0 < x) :
    creepingProbability P X (fun _ => ⊤) x = 0 := by
  classical
  suffices h : P {w | PassageFinite X (fun _ => ⊤) x w ∧
      passageOvershoot X (fun _ => ⊤) x w = 0} = 0 by
    simp [creepingProbability, h]
  have hnull : ∀ᵐ w ∂P, ¬ (PassageFinite X (fun _ => ⊤) x w ∧
      passageOvershoot X (fun _ => ⊤) x w = 0) := by
    filter_upwards [hX.2.1,hX.2.2.2.2,hF] with w h0 hpath hfin
    rintro ⟨hf,hz⟩
    change strictUpcrossing X (fun _ => ⊤) x w ≠ ⊤ at hf
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hf
    have hxt : X t w = x := by
      change X ((strictUpcrossing X (fun _ => ⊤) x w).untopD 0) w - x = 0 at hz
      rw [← ht, WithTop.untopD_coe, sub_eq_zero] at hz
      exact hz
    have hw := exactCreepingHasImmediatelyLaterMaximumContactsV1 X w x t
      (by simpa [h0] using hx.le) (fun u => (hpath u).1) ht.symm hxt
    let C := {s : NNReal | 0 < s ∧ s ≤ t+1 ∧ s ∈ MaximumContactTimes X w}
    let A := C \ {t}
    have hA : A.Finite := (hfin (t+1)).subset sdiff_subset
    have htA : t ∉ A := by simp [A]
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hA.isClosed.isOpen_compl.mem_nhds htA)
    let δ : NNReal := min (⟨ε/2, by positivity⟩ : NNReal) 1
    have hδ : 0 < δ := lt_min (by change 0 < ε/2; positivity) (by simp)
    obtain ⟨s,hs,hc⟩ := hw (t+δ) (lt_add_of_pos_right t hδ)
    have hst : (t : ℝ) ≤ s := by exact_mod_cast hs.1.le
    have hs' : (s : ℝ) < (t : ℝ) + δ := by exact_mod_cast hs.2
    have he : (δ : ℝ) ≤ ε / 2 := by exact_mod_cast (min_le_left (⟨ε/2, by positivity⟩ : NNReal) 1)
    have hd : dist s t < ε := by
      change |(s : ℝ) - (t : ℝ)| < ε
      rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      linarith
    exact (hBall hd : s ∉ A) ⟨⟨(show (0 : NNReal) ≤ t from bot_le).trans_lt hs.1,
      hs.2.le.trans (add_le_add_right (min_le_right _ _) _),hc⟩,by simpa using hs.1.ne'⟩

  simpa only [not_not] using ae_iff.mp hnull

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (L : NNReal → Ω → NNReal) (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hI : IsIrregularFor P X 0 (Ici 0)) (x : ℝ) (hx : 0 < x) :
    creepingProbability P X (fun _ => ⊤) x = 0 := by
  apply locallyFiniteMaximumContactsExcludeCreepingV1 P X hX _ x hx
  obtain ⟨rate,hrate,M,hM,hTail,hInd,hPath,hCount⟩ := hL.2.2.2.2.2.2.2 hI
  filter_upwards [hCount] with w hw t
  obtain ⟨hf,_⟩ := hw t
  exact hf

