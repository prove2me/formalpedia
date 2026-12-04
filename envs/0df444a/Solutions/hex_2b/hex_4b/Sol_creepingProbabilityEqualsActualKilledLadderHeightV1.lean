-- Prove2me | solution 1 for creepingProbabilityEqualsActualKilledLadderHeightV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:32:42.866094+00:00
-- url     : https://prove2.me/submissions/93bd818c-1af1-4702-b25d-09ec117f9d0d

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_8f.hex_c0.Thm_Kyprianou_Ch06_WorkerC_inverseMeshRunningMaximumMeasurableVersion
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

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

private theorem exactCreepingHasImmediatelyLaterMaximumContactsV1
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

private theorem strictLadderCrossingClockContactV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (w : Ω) (t : NNReal) (x : ℝ)
    (hL : Monotone (fun u => L u w))
    (hR : ContinuousWithinAt (fun u => L u w) (Ici t) t)
    (hUp : ∀ u > t, L t w < L u w)
    (hPre : ∀ u ≤ t, runningMaximum X u w ≤ x)
    (hPost : ∀ u > t, x < runningMaximum X u w) :
    let Y := fun r z => runningMaximum X ((inverseLocalTime L r z).untopD 0) z
    let death := fun z => sSup (Set.range fun u => (L u z : WithTop NNReal))
    strictUpcrossing Y death x w = (L t w : WithTop NNReal) ∧
      passageOvershoot Y death x w = runningMaximum X t w - x := by
  classical
  dsimp only
  let T := fun r => inverseLocalTime L r w
  let D := sSup (Set.range fun u => (L u w : WithTop NNReal))
  let M := fun u => runningMaximum X u w
  have hInvLE (r u : NNReal) (h : r < L u w) : T r ≤ (u : WithTop NNReal) := by
    exact sInf_le ⟨u,h,rfl⟩
  have hInvLT (r u : NNReal) (h : T r < (u : WithTop NNReal)) : r < L u w := by
    change sInf ((fun v : NNReal => (v : WithTop NNReal)) '' {v | r < L v w}) <
      (u : WithTop NNReal) at h
    obtain ⟨_,⟨v,hv,rfl⟩,hvu⟩ := sInf_lt_iff.mp h
    exact hv.trans_le (hL (WithTop.coe_lt_coe.mp hvu).le)
  have hInvAt : T (L t w) = (t : WithTop NNReal) := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨y,hty,hy⟩ := exists_between h
      obtain ⟨u,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hy)
      exact (not_le_of_gt hy) (hInvLE _ _ (hUp _ (WithTop.coe_lt_coe.mp hty)))
    · exact le_of_not_gt fun h => (lt_irrefl _) (hInvLT _ _ h)
  have hSurv (r : NNReal) (hr : (r : WithTop NNReal) < D) : T r ≠ ⊤ := by
    obtain ⟨_,⟨u,rfl⟩,hu⟩ := lt_sSup_iff.mp hr
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (hInvLE r u (WithTop.coe_lt_coe.mp hu))
  have hLater (r : NNReal) (hr : L t w < r) : (t : WithTop NNReal) < T r := by
    have ev : ∀ᶠ u in 𝓝[Ici t] t, L u w < r :=
      hR.eventually (Iio_mem_nhds hr)
    have ev' : ∀ᶠ u in 𝓝[Ioi t] t, L u w < r :=
      ev.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
    haveI : (𝓝[Ioi t] t).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨u,hu⟩ := (ev'.and (self_mem_nhdsWithin : ∀ᶠ u in 𝓝[Ioi t] t, u ∈ Ioi t)).exists
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hu.2)
      (le_of_not_gt fun h => (not_lt_of_ge hu.1.le) (hInvLT _ _ h))
  let C : Set (WithTop NNReal) := (fun r : NNReal => (r : WithTop NNReal)) ''
    {r | 0 < r ∧ (r : WithTop NNReal) < D ∧ x < M ((T r).untopD 0)}
  have hC (r : NNReal) : (r : WithTop NNReal) ∈ C ↔
      L t w < r ∧ (r : WithTop NNReal) < D := by
    constructor
    · rintro ⟨q,⟨_,hD,hY⟩,he⟩
      have hqr : q = r := WithTop.coe_injective he
      subst q
      refine ⟨lt_of_not_ge fun h => ?_,hD⟩
      have hinv : T r ≤ (t : WithTop NNReal) := by
        rw [← hInvAt]
        exact sInf_le_sInf fun _ ⟨u,hu,he⟩ => ⟨u,h.trans_lt hu,he⟩
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (hSurv r hD)
      rw [← hu,WithTop.untopD_coe] at hY
      exact (not_lt_of_ge (hPre u (WithTop.coe_le_coe.mp (hu ▸ hinv)))) hY
    · rintro ⟨hrt,hrD⟩
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (hSurv r hrD)
      have htu : t < u := WithTop.coe_lt_coe.mp (hu ▸ hLater r hrt)
      exact ⟨r,⟨lt_of_le_of_lt (show 0 ≤ L t w from bot_le) hrt,hrD,by rw [← hu,WithTop.untopD_coe]; exact hPost u htu⟩,rfl⟩
  have htD : (L t w : WithTop NNReal) < D := by
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (hUp (t+1) (by simp)))
      (le_sSup (Set.mem_range_self (t+1)))
  have hCross : sInf C = (L t w : WithTop NNReal) := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨y,hy1,hy2⟩ := exists_between (lt_min h htD)
      obtain ⟨u,rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt (lt_of_lt_of_le hy2 (min_le_right ..)))
      exact (not_le_of_gt (lt_of_lt_of_le hy2 (min_le_left ..)))
        (sInf_le ((hC u).mpr ⟨WithTop.coe_lt_coe.mp hy1, lt_of_lt_of_le hy2 (min_le_right ..)⟩))
    · apply le_sInf
      rintro _ ⟨r,hr,rfl⟩
      exact WithTop.coe_le_coe.mpr ((hC r).mp ⟨r,hr,rfl⟩).1.le
  change sInf C = (L t w : WithTop NNReal) ∧
    M ((T ((sInf C).untopD 0)).untopD 0) - x = M t - x
  rw [hCross,WithTop.untopD_coe,hInvAt,WithTop.untopD_coe]
  exact ⟨rfl,rfl⟩

private theorem maximumContactInOpenIntervalForcesLocalTimeGrowthV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (w : Ω) (t u c : NNReal) (h : HasLocalTimeSupportAtMaximum X L w)
    (htc : t < c) (hcu : c < u) (hc : c ∈ MaximumContactTimes X w) :
    L t w < L u w := by
  obtain ⟨f,hf,hs⟩ := h
  let μ := f.measure + ENNReal.ofReal (L 0 w : ℝ) • Measure.dirac 0
  have hcs : c ∈ μ.support := by
    change c ∈ (f.measure + ENNReal.ofReal (L 0 w : ℝ) • Measure.dirac 0).support
    rw [hs]
    exact subset_closure hc
  have hg := (Measure.mem_support_iff_forall c).mp hcs (Ioc t u) (Ioc_mem_nhds htc hcu)
  have hd : Measure.dirac (0 : NNReal) (Ioc t u) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Ioc]
    simp [not_lt_of_ge (show (0:NNReal) ≤ t from bot_le)]
  change 0 < μ (Ioc t u) at hg
  dsimp only [μ] at hg
  rw [Measure.add_apply,Measure.smul_apply,hd,smul_zero,add_zero,f.measure_Ioc,
    ENNReal.ofReal_pos,sub_pos,hf,hf,NNReal.coe_lt_coe] at hg
  exact hg

private theorem strictKilledCreepingExcludesOpenCrossingGapV1
    {Ω : Type} (Y : NNReal → Ω → ℝ) (D : Ω → WithTop NNReal)
    (w : Ω) (x δ : ℝ) (hδ : 0 < δ) (t : NNReal)
    (hT : strictUpcrossing Y D x w = (t : WithTop NNReal))
    (hval : Y t w = x)
    (hR : ContinuousWithinAt (fun u => Y u w) (Ici t) t)
    (hgap : ∀ s : NNReal, 0 < s → (s : WithTop NNReal) < D w →
      x < Y s w → x + δ ≤ Y s w) : False := by
  let C : Set (WithTop NNReal) := (fun r : NNReal => (r : WithTop NNReal)) ''
    {r | 0 < r ∧ (r : WithTop NNReal) < D w ∧ x < Y r w}
  change sInf C = (t : WithTop NNReal) at hT
  have hh : Y t w < x+δ := by rw [hval]; linarith
  have he : {u : NNReal | Y u w < x+δ} ∈ 𝓝[Ici t] t :=
    hR.eventually (Iio_mem_nhds hh)
  obtain ⟨U,hU,hUS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp hU
  let a : NNReal := ⟨ε/2, by positivity⟩
  have ha : 0 < a := by change 0 < ε/2; positivity
  have hInf : sInf C < ((t+a : NNReal) : WithTop NNReal) := by
    rw [hT,WithTop.coe_lt_coe]
    exact lt_add_of_pos_right t ha
  obtain ⟨_,⟨s,⟨hs0,hsD,hxs⟩,rfl⟩,hs⟩ := sInf_lt_iff.mp hInf
  have hst : t ≤ s := by
    have hle : sInf C ≤ (s : WithTop NNReal) := sInf_le ⟨s,⟨hs0,hsD,hxs⟩,rfl⟩
    rwa [hT,WithTop.coe_le_coe] at hle
  have hd : dist s t < ε := by
    change |(s : ℝ) - (t : ℝ)| < ε
    have hst' : (t : ℝ) ≤ s := by exact_mod_cast hst
    rw [abs_of_nonneg (sub_nonneg.mpr hst')]
    have hh' : (s : ℝ) < (t : ℝ) + a := by exact_mod_cast (WithTop.coe_lt_coe.mp hs)
    change (s : ℝ) < (t : ℝ) + ε/2 at hh'
    linarith
  exact (hUS ⟨hεU hd,hst⟩).not_ge (hgap s hs0 hsD hxs)

private theorem finiteInverseLocalTimeHeightRightContinuousV1
    {Ω : Type} (L : NNReal → Ω → NNReal) (X : NNReal → Ω → ℝ) (w : Ω)
    (hM : ∀ t, ContinuousWithinAt (fun s => runningMaximum X s w) (Ici t) t)
    (r : NNReal) (hR : inverseLocalTime L r w ≠ ⊤) :
    ContinuousWithinAt (fun q => runningMaximum X ((inverseLocalTime L q w).untopD 0) w)
      (Ici r) r := by
  let T := fun q => inverseLocalTime L q w
  obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hR
  have hInvLE (q u : NNReal) (h : q < L u w) : T q ≤ (u : WithTop NNReal) :=
    sInf_le ⟨u,h,rfl⟩
  have hW (b : WithTop NNReal) (hb : T r < b) :
      ∃ u : NNReal, r < L u w ∧ (u : WithTop NNReal) < b := by
    change sInf ((fun u : NNReal => (u : WithTop NNReal)) '' {u | r < L u w}) < b at hb
    obtain ⟨_,⟨u,hu,rfl⟩,hb'⟩ := sInf_lt_iff.mp hb
    exact ⟨u,hu,hb'⟩
  obtain ⟨u,hu,_⟩ := hW ⊤ (lt_top_iff_ne_top.mpr hR)
  have hSurv : ∀ᶠ s in 𝓝[Ici r] r, T s ≠ ⊤ := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hu)] with s hs
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (hInvLE s u hs)
  have hLower : ∀ᶠ s in 𝓝[Ici r] r, a ≤ (T s).untopD 0 := by
    filter_upwards [hSurv, (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[Ici r] r, s ∈ Ici r)] with s hfin hs
    have hm : T r ≤ T s := sInf_le_sInf fun _ ⟨v,hv,he⟩ => ⟨v,show r < L v w from (show r ≤ s from hs).trans_lt hv,he⟩
    obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp hfin
    change (a : WithTop NNReal) = T r at ha
    rw [← ha,← hb,WithTop.coe_le_coe] at hm
    simpa only [← hb,WithTop.untopD_coe] using hm
  have hLim : Tendsto (fun s => (T s).untopD 0) (𝓝[Ici r] r) (𝓝[Ici a] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_order.2 ⟨?_,?_⟩,hLower⟩
    · intro b hb
      filter_upwards [hLower] with s hs using hb.trans_le hs
    · intro b hb
      have hb' : T r < (b : WithTop NNReal) := by
        change (a : WithTop NNReal) = T r at ha
        rw [← ha,WithTop.coe_lt_coe]
        exact hb
      obtain ⟨v,hv,hvb⟩ := hW b hb'
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hv)] with s hs
      have ht := hInvLE s v hs
      obtain ⟨c,hc⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
      rw [← hc, WithTop.untopD_coe]
      exact WithTop.coe_lt_coe.mp (lt_of_le_of_lt (hc ▸ ht) hvb)
  change (a : WithTop NNReal) = T r at ha
  change Tendsto (fun s => runningMaximum X ((T s).untopD 0) w)
    (𝓝[Ici r] r) (𝓝 (runningMaximum X ((T r).untopD 0) w))
  rw [← ha,WithTop.untopD_coe]
  have hMw : Tendsto (fun v : NNReal => runningMaximum X v w) (𝓝[Ici a] a)
      (𝓝 (runningMaximum X a w)) := hM a
  have hcom := hMw.comp hLim
  exact hcom


theorem creepingEventEqualsInverseClockHeightCreepingEventV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (w : Ω) (x : ℝ) (hx : X 0 w ≤ x)
    (hLX : Monotone (fun u => L u w))
    (hLR : ∀ t, ContinuousWithinAt (fun u => L u w) (Ici t) t)
    (hXR : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hMR : ∀ t, ContinuousWithinAt (fun u => runningMaximum X u w) (Ici t) t)
    (hBdd : ∀ u, BddAbove ((fun v => X v w) '' Icc 0 u))
    (hSupport : HasLocalTimeSupportAtMaximum X L w) :
    let Y := fun r z => runningMaximum X ((inverseLocalTime L r z).untopD 0) z
    let D := fun z => sSup (range fun u => (L u z : WithTop NNReal))
    (PassageFinite X (fun _ => ⊤) x w ∧ passageOvershoot X (fun _ => ⊤) x w = 0) ↔
      (PassageFinite Y D x w ∧ passageOvershoot Y D x w = 0) := by
  classical
  dsimp only
  let Y := fun r z => runningMaximum X ((inverseLocalTime L r z).untopD 0) z
  let D := fun z => sSup (range fun u => (L u z : WithTop NNReal))
  let T := strictUpcrossing X (fun _ => ⊤) x w
  change (T ≠ ⊤ ∧ X (T.untopD 0) w - x = 0) ↔
    (PassageFinite Y D x w ∧ passageOvershoot Y D x w = 0)
  have hFromHigher (q : NNReal) (hq : (q : WithTop NNReal) < D w) (hy : x < Y q w) :
      ∃ u : NNReal, T ≤ (u : WithTop NNReal) ∧
        inverseLocalTime L q w = (u : WithTop NNReal) := by
    obtain ⟨_,⟨v,rfl⟩,hv⟩ := lt_sSup_iff.mp hq
    have hinv : inverseLocalTime L q w ≤ (v : WithTop NNReal) :=
      sInf_le ⟨v,WithTop.coe_lt_coe.mp hv,rfl⟩
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hinv)
    have hy' : x < runningMaximum X u w := by simpa only [Y,← hu,WithTop.untopD_coe] using hy
    obtain ⟨s,hs,hsx⟩ : ∃ s ∈ Icc 0 u, x < X s w := by
      by_contra! h
      exact hy'.not_ge (csSup_le ⟨X 0 w,0,⟨le_rfl,(show (0 : NNReal) ≤ u from bot_le)⟩,rfl⟩
        (fun y ⟨z,hz,he⟩ => he ▸ h z hz))
    have hs0 : 0 < s := pos_of_ne_zero (fun h => hx.not_gt (h ▸ hsx))
    have hTs : T ≤ (s : WithTop NNReal) := sInf_le ⟨s,⟨hs0,WithTop.coe_lt_top _,hsx⟩,rfl⟩
    exact ⟨u,hTs.trans (WithTop.coe_le_coe.mpr hs.2),hu.symm⟩
  constructor
  · rintro ⟨hT,hzero⟩
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hT
    have hxt : X t w = x := by simpa only [← ht,WithTop.untopD_coe,sub_eq_zero] using hzero
    obtain ⟨hPre,hNear,_,hMax⟩ :=
      firstStrictPassageContactGeometryV1 X w x t hx (hXR t) ht.symm
    have hh : ∀ u > t, L t w < L u w := by
      intro u hu
      obtain ⟨c,hc,hcM⟩ := exactCreepingHasImmediatelyLaterMaximumContactsV1 X w x t hx hXR ht.symm hxt u hu
      exact maximumContactInOpenIntervalForcesLocalTimeGrowthV1 X L w t u c hSupport hc.1 hc.2 hcM
    have hpre : ∀ u ≤ t, runningMaximum X u w ≤ x := by
      intro u hu
      unfold runningMaximum
      have hne : ((fun v => X v w) '' Icc 0 u).Nonempty :=
        ⟨X 0 w,0,⟨le_rfl,(show (0 : NNReal) ≤ u from bot_le)⟩,rfl⟩
      apply csSup_le hne
      rintro _ ⟨s,hs,rfl⟩
      obtain hst | hst := (hs.2.trans hu).lt_or_eq
      · exact hPre s hst
      · exact hst.symm ▸ hxt.le
    have hpost : ∀ u > t, x < runningMaximum X u w := by
      intro u hu
      obtain ⟨s,hs,hxs⟩ := hNear u hu
      exact hxs.trans_le (le_csSup (hBdd u) ⟨s,⟨bot_le,hs.2.le⟩,rfl⟩)
    obtain ⟨hCross,hOv⟩ :=
      strictLadderCrossingClockContactV1 X L w t x hLX (hLR t) hh hpre hpost
    refine ⟨by change strictUpcrossing Y D x w ≠ ⊤; rw [hCross]; exact WithTop.coe_ne_top,?_⟩
    change passageOvershoot Y D x w = 0
    rw [hOv,← hMax,hxt,sub_self]
  · rintro ⟨hPass,hOv⟩
    let B := strictUpcrossing Y D x w
    change B ≠ ⊤ at hPass
    obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp hPass
    have hby : Y b w = x := by
      simpa only [passageOvershoot,passageFiniteTime,show strictUpcrossing Y D x w = (b : WithTop NNReal) from hb.symm,
        WithTop.untopD_coe,sub_eq_zero] using hOv
    obtain ⟨_,⟨q,⟨hq0,hqD,hqy⟩,rfl⟩,hqb⟩ := sInf_lt_iff.mp (lt_top_iff_ne_top.mpr hPass)
    obtain ⟨u,hTu,_⟩ := hFromHigher q hqD hqy
    have hT : T ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hTu
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hT
    have hbt : (b : WithTop NNReal) < D w := by
      have hBq : B ≤ (q : WithTop NNReal) := sInf_le ⟨q,⟨hq0,hqD,hqy⟩,rfl⟩
      exact lt_of_le_of_lt (hb ▸ hBq) hqD
    have hfinb : inverseLocalTime L b w ≠ ⊤ := by
      obtain ⟨_,⟨s,rfl⟩,hs⟩ := lt_sSup_iff.mp hbt
      have hInvLe : inverseLocalTime L b w ≤ (s : WithTop NNReal) :=
        sInf_le ⟨s,show b < L s w from WithTop.coe_lt_coe.mp hs,rfl⟩
      exact ne_top_of_le_ne_top WithTop.coe_ne_top hInvLe
    obtain ⟨_,_,hxt,_⟩ := firstStrictPassageContactGeometryV1 X w x t hx (hXR t) ht.symm
    refine ⟨hT,?_⟩
    rw [← ht,WithTop.untopD_coe,sub_eq_zero]
    suffices h : ¬ x < X t w from le_antisymm (le_of_not_gt h) hxt
    intro hgt
    apply strictKilledCreepingExcludesOpenCrossingGapV1 Y D w x (X t w-x)
      (sub_pos.mpr hgt) b hb.symm hby
      (finiteInverseLocalTimeHeightRightContinuousV1 L X w hMR b hfinb)
    intro r hr0 hrD hry
    obtain ⟨v,hTv,hInv⟩ := hFromHigher r hrD hry
    rw [← ht] at hTv
    have hTv' := WithTop.coe_le_coe.mp hTv
    change x + (X t w - x) ≤ runningMaximum X ((inverseLocalTime L r w).untopD 0) w
    rw [hInv,WithTop.untopD_coe]
    have hMem : X t w ∈ (fun u => X u w) '' Icc 0 v := ⟨t,⟨bot_le,hTv'⟩,rfl⟩
    have hLow : X t w ≤ runningMaximum X v w := le_csSup (hBdd v) hMem
    linarith only [hLow]

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (x : ℝ) (hx : 0 < x) :
    let Y := fun r z => runningMaximum X ((inverseLocalTime L r z).untopD 0) z
    let D := fun z => sSup (range fun u => (L u z : WithTop NNReal))
    creepingProbability P X (fun _ => ⊤) x = creepingProbability P Y D x := by
  dsimp only
  obtain ⟨M,_,hM⟩ := WorkerC.inverseMeshRunningMaximumMeasurableVersion P X hX
  unfold creepingProbability
  congr 1
  apply measure_congr
  filter_upwards [hX.2.1,hX.2.2.2.2,hL.2.2.2.1,hM] with w h0 hPath hl hm
  have hb (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
    obtain ⟨z,hz⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun r => X r w) (fun r => (hPath r).1)
      (fun r => by
        rcases (hPath r).2 with h | h
        · subst r; exact ⟨X 0 w,by simp⟩
        · exact h) t
    exact ⟨z,fun y ⟨r,hr,he⟩ => he ▸ hz ⟨⟨r,hr⟩,rfl⟩⟩
  exact propext (creepingEventEqualsInverseClockHeightCreepingEventV1 X L w x
    (h0.symm ▸ hx.le) hl.2.1 hl.1 (fun t => (hPath t).1) hm.2 hb hl.2.2)

