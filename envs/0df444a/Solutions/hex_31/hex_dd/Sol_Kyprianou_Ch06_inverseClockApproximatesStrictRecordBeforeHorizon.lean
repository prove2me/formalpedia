-- Prove2me | solution 1 for Kyprianou.Ch06.inverseClockApproximatesStrictRecordBeforeHorizon
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:41:15.437327+00:00
-- url     : https://prove2.me/submissions/df6cf7b4-e4e9-4ae3-8535-9a1bef4f20d4

import Theorems.hex_44.hex_3a.Thm_Kyprianou_Ch06_closedRegularStoppedRationalGerm
import Theorems.hex_6a.hex_cf.Thm_Kyprianou_Ch06_Bridges_closedPositiveEntranceRegularOrIrregularV2
import Theorems.hex_ec.hex_79.Thm_Kyprianou_Ch06_strictPassagePrefixSupremumSplit
import Theorems.hex_2b.hex_9f.Thm_Kyprianou_Ch06_maximumConstantInsideClockPlateau
import Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Every strict record is approximated by a finite inverse level before a later horizon. -/
theorem solution {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L) :
    ∀ᵐ w ∂P, ∀ a b : NNReal, a < b →
      ∀ x : ℚ, 0 < x → (x:ℝ) < runningMaximum X a w →
      ∃ s : NNReal, inverseLocalTime L s w < (b:WithTop NNReal) ∧
        (x:ℝ) ≤ runningMaximum X ((inverseLocalTime L s w).untopD 0) w := by
  classical
  let Y0 : NNReal → Omega → ℝ := fun t w => X t w - X 0 w
  let Y : NNReal → NullMeasurableSpace Omega P → ℝ := fun t w => Y0 t w
  let _ : IsProbabilityMeasure P.completion := ⟨show P univ = 1 from measure_univ⟩
  have hId : @Measurable (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) := fun _ hs => hs.nullMeasurableSet
  have hmap : @Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) P.completion = P := by
    ext A hA
    rw [Measure.map_apply hId hA]
    rfl
  have hEq : ∀ᵐ w ∂P, ∀ t, Y0 t w = X t w := by
    filter_upwards [hX.2.1] with w hw
    intro t
    change X t w - X 0 w = X t w
    rw [hw,sub_zero]
  have hEqC : ∀ᵐ w ∂P.completion, ∀ t, Y t w = X t w := hEq
  have hm0 (t : NNReal) : Measurable (Y0 t) := (hX.1 t).sub (hX.1 0)
  have hm (t : NNReal) : Measurable (Y t) := fun _ hs => (hm0 t hs).nullMeasurableSet
  have hmapf (f : Omega → ℝ) (hf : Measurable f) :
      P.completion.map (fun w : NullMeasurableSpace Omega P => f w) = P.map f := by
    have hfc : Measurable (fun w : NullMeasurableSpace Omega P => f w) :=
      fun _ hs => (hf hs).nullMeasurableSet
    ext A hA
    rw [Measure.map_apply hfc hA,Measure.map_apply hf hA]
    rfl
  have hY : IsRealLevyProcess P.completion Y := by
    refine ⟨hm,Eventually.of_forall (fun w => by simp [Y,Y0]),?_,?_,?_⟩
    · intro s t
      have h1 : (fun w : NullMeasurableSpace Omega P => Y (s+t) w-Y s w) =
          (fun w : NullMeasurableSpace Omega P => X (s+t) w-X s w) := by
        funext w
        dsimp [Y,Y0]
        ring
      rw [h1, hmapf (fun w => X (s+t) w-X s w) ((hX.1 (s+t)).sub (hX.1 s))]
      have hh : Y t =ᵐ[P.completion] (fun w : NullMeasurableSpace Omega P => X t w) :=
        hEqC.mono (fun w hw => hw t)
      rw [Measure.map_congr hh,hmapf (X t) (hX.1 t)]
      exact hX.2.2.1 s t
    · intro n ts hts A hA
      change P {w | ∀ i : Fin n, Y0 (ts i.succ) w-Y0 (ts i.castSucc) w ∈ A i} =
        ∏ i : Fin n, P {w | Y0 (ts i.succ) w-Y0 (ts i.castSucc) w ∈ A i}
      have hdiff (u v : NNReal) (w : Omega) :
          Y0 u w - Y0 v w = X u w - X v w := by
        dsimp [Y0]
        ring
      simp only [hdiff]
      exact hX.2.2.2.1 n ts hts A hA
    · have hc : ∀ᵐ w ∂P.completion, ∀ t : NNReal,
          ContinuousWithinAt (fun u => X u w) (Ici t) t ∧
          (t = 0 ∨ ∃ r : ℝ, Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (nhds r)) :=
        hX.2.2.2.2
      filter_upwards [hEqC,hc] with w hw hcw
      have heq : (fun t => Y t w) = fun t => X t w := funext hw
      change ∀ t : NNReal, ContinuousWithinAt (fun u => Y u w) (Ici t) t ∧
        (t = 0 ∨ ∃ r : ℝ, Tendsto (fun u => Y u w) (nhdsWithin t (Iio t)) (nhds r))
      rw [heq]
      exact hcw
  have hzeroLaw : P.completion {w | firstEntranceTime Y 0 (Ici 0) w = 0} =
      P {w | firstEntranceTime X 0 (Ici 0) w = 0} := by
    change P {w | firstEntranceTime Y0 0 (Ici 0) w = 0} = _
    apply measure_congr
    filter_upwards [hEq] with w hw
    apply propext
    change (firstEntranceTime Y0 0 (Ici 0) w = 0) ↔ (firstEntranceTime X 0 (Ici 0) w = 0)
    unfold firstEntranceTime
    simp only [hw]
  have hdich : IsRegularFor P X 0 (Ici 0) ∨ IsIrregularFor P X 0 (Ici 0) := by
    rcases Bridges.closedPositiveEntranceRegularOrIrregularV2 P.completion Y hY with h|h
    · left
      unfold IsRegularFor at h ⊢
      exact hzeroLaw.symm.trans h
    · right
      unfold IsIrregularFor at h ⊢
      exact hzeroLaw.symm.trans h
  have hpath : ∀ᵐ w ∂P,
      (∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t) ∧
      (∀ t, BddAbove ((fun u => X u w) '' Icc 0 t)) ∧
      X 0 w = 0 ∧ Monotone (fun t => L t w) ∧ HasLocalTimeSupportAtMaximum X L w := by
    filter_upwards [hX.2.2.2.2,Bridges.genericCadlag P X hX.2.2.2.2,hX.2.1,hL.2.2.2.1] with w hr hc hz hcl
    exact ⟨fun t => (hr t).1,fun t => by
      simpa using Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun u => X u w) hc 1 t,
      hz,hcl.2.1,hcl.2.2⟩
  have hpass (w : Omega)
      (hr : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
      (hbd : ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
      (hz : X 0 w = 0) (a : NNReal) (x : ℚ) (hx : 0 < x)
      (hxa : (x:ℝ) < runningMaximum X a w) :
      ∃ u : NNReal, firstEntranceTime X 0 (Ioi (x:ℝ)) w = (u:WithTop NNReal) ∧
        0 < u ∧ u ≤ a ∧ (x:ℝ) ≤ X u w ∧ X u w = runningMaximum X u w := by
    let tau := firstEntranceTime X 0 (Ioi (x:ℝ)) w
    have htau : tau = sInf ((fun r : NNReal => (r:WithTop NNReal)) ''
        {r | 0 < r ∧ (x:ℝ) < X r w}) := by
      simp [tau,firstEntranceTime]
    have hsplit := strictPassagePrefixSupremumSplit (fun r => X r w) (x:ℝ) hr hbd
    dsimp only at hsplit
    rw [← htau] at hsplit
    have hta : tau ≤ (a:WithTop NNReal) := hsplit.2.1 a hxa
    have ht : tau ≠ ⊤ := ne_of_lt (hta.trans_lt (WithTop.coe_lt_top a))
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp ht
    have hua : u ≤ a := WithTop.coe_le_coe.mp (hu ▸ hta)
    have hxu := (hsplit.2.2 u a hu.symm hua).1
    have hu0 : 0 < u := by
      by_contra! hh
      have hzero : u = 0 := le_antisymm hh zero_le
      rw [hzero,hz] at hxu
      exact (not_le_of_gt (by exact_mod_cast hx : (0:ℝ) < (x:ℝ))) hxu
    have he := (hsplit.2.2 u u hu.symm le_rfl).2
    have hs : sSup ((fun r : NNReal => X (u+r) w-X u w) '' Icc 0 (u-u)) = 0 := by
      simp
    change runningMaximum X u w = _ at he
    rw [hs,add_zero] at he
    exact ⟨u,hu.symm,hu0,hua,hxu,he.symm⟩
  have hfinish (w : Omega) (hm : Monotone (fun t => L t w))
      (hbd : ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
      (x : ℚ) (u v b s : NNReal) (hvb : v < b) (hxu : (x:ℝ) ≤ X u w)
      (hbefore : ∀ t < u, L t w ≤ s) (hafter : s < L v w) :
      ∃ r : NNReal, inverseLocalTime L r w < (b:WithTop NNReal) ∧
        (x:ℝ) ≤ runningMaximum X ((inverseLocalTime L r w).untopD 0) w := by
    have hle : (u:WithTop NNReal) ≤ inverseLocalTime L s w := by
      apply le_sInf
      rintro _ ⟨t,ht,rfl⟩
      apply WithTop.coe_le_coe.mpr
      by_contra! hh
      exact (not_lt_of_ge (hbefore t hh)) ht
    have hv : inverseLocalTime L s w ≤ (v:WithTop NNReal) := sInf_le ⟨v,hafter,rfl⟩
    have hfin : inverseLocalTime L s w ≠ ⊤ := ne_of_lt (hv.trans_lt (WithTop.coe_lt_top v))
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp hfin
    rw [← hr] at hle
    refine ⟨s,hv.trans_lt (WithTop.coe_lt_coe.mpr hvb),?_⟩
    rw [← hr,WithTop.untopD_coe]
    exact hxu.trans (le_csSup (hbd r) ⟨u,⟨zero_le,WithTop.coe_le_coe.mp hle⟩,rfl⟩)
  rcases hdich with hreg|hirr
  · filter_upwards [hpath,closedRegularStoppedRationalGerm P X hX hreg] with w hp hg
    rcases hp with ⟨hr,hbd,hz,hm,hsupp⟩
    intro a b hab x hx hxa
    obtain ⟨u,hu,hu0,hua,hxu,hcontact⟩ := hpass w hr hbd hz a x hx hxa
    obtain ⟨v,huv,hvb⟩ := exists_between (hua.trans_lt hab)
    have huvR : (0:ℝ) < (v:ℝ)-(u:ℝ) := sub_pos.mpr (by exact_mod_cast huv)
    obtain ⟨d,hd,hdv⟩ := exists_rat_btwn huvR
    have hdt : 0 < d := by exact_mod_cast hd
    have hg' := hg x
    dsimp only at hg'
    rw [hu,WithTop.untopD_coe] at hg'
    obtain ⟨q,hq,hqd,hqval⟩ := hg' (WithTop.coe_ne_top) d hdt
    let r := u + Real.toNNReal (q:ℝ)
    have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
    have hur : u < r := lt_add_of_pos_right _ (Real.toNNReal_pos.mpr hqr)
    have hrv : r < v := by
      apply NNReal.coe_lt_coe.mp
      change (u:ℝ)+(Real.toNNReal (q:ℝ):ℝ) < (v:ℝ)
      rw [Real.coe_toNNReal _ hqr.le]
      have hqd' : (q:ℝ) < (d:ℝ) := by exact_mod_cast hqd
      linarith
    have hLuv : L u w < L v w := by
      by_contra! hle
      have he := le_antisymm (hm huv.le) hle
      have hmax := maximumConstantInsideClockPlateau X L w hr hbd hsupp u r v hur.le hrv he
      have hval : X r w ≤ runningMaximum X r w := le_csSup (hbd r) ⟨r,⟨zero_le,le_rfl⟩,rfl⟩
      have hc : X r w = runningMaximum X r w := by
        apply le_antisymm hval
        rw [hmax,← hcontact]
        exact hqval
      exact (Bridges.clockPlateauInteriorNoContactV2 X L w u r v (L u w)
        hur hrv ⟨rfl,he.symm⟩ hsupp) hc
    exact hfinish w hm hbd x u v b (L u w) hvb hxu
      (fun t ht => hm ht.le) hLuv
  · obtain ⟨lam,hlam,M,hM,hLaw,hInd,hIndX,hrepr⟩ := hL.2.2.2.2.2.2.2 hirr
    have hpos : ∀ᵐ w ∂P, ∀ i, 0 < M i w := by
      apply ae_all_iff.mpr
      intro i
      have h := hLaw i 0
      rw [NNReal.coe_zero,mul_zero,Real.exp_zero,ENNReal.ofReal_one] at h
      have hmset : MeasurableSet {w | 0 < M i w} := (hM i) (measurableSet_Ioi : MeasurableSet (Ioi (0:NNReal)))
      apply (ae_iff_measure_eq hmset.nullMeasurableSet).mpr
      rw [measure_univ]
      exact h
    filter_upwards [hpath,hpos,hrepr] with w hp hMp hrep
    rcases hp with ⟨hr,hbd,hz,hm,hsupp⟩
    intro a b hab x hx hxa
    obtain ⟨u,hu,hu0,hua,hxu,hcontact⟩ := hpass w hr hbd hz a x hx hxa
    let C (t : NNReal) := {v : NNReal | 0 < v ∧ v ≤ t ∧ X v w = runningMaximum X v w}
    obtain ⟨fu,hLu⟩ := hrep u
    let n := fu.toFinset.card
    have hn : 0 < n := Finset.card_pos.mpr ⟨u,fu.mem_toFinset.mpr ⟨hu0,le_rfl,hcontact⟩⟩
    let s := ∑ i ∈ Finset.range n, M i w
    have hafter : s < L u w := by
      rw [hLu]
      change s < ∑ i ∈ Finset.range (n+1), M i w
      rw [Finset.sum_range_succ]
      exact lt_add_of_pos_right _ (hMp n)
    have hbefore (t : NNReal) (ht : t < u) : L t w ≤ s := by
      obtain ⟨ft,hLt⟩ := hrep t
      have hsub : ft.toFinset ⊂ fu.toFinset := by
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · intro v hv
          rw [fu.mem_toFinset,ft.mem_toFinset] at *
          exact ⟨hv.1,hv.2.1.trans ht.le,hv.2.2⟩
        · intro he
          have hm : u ∈ fu.toFinset := fu.mem_toFinset.mpr ⟨hu0,le_rfl,hcontact⟩
          rw [← he,ft.mem_toFinset] at hm
          exact (not_le_of_gt ht) hm.2.1
      have hcard := Finset.card_lt_card hsub
      rw [hLt]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        rw [Finset.mem_range] at hi ⊢
        change i < n
        change ft.toFinset.card < n at hcard
        omega
      · intro i hi hn'
        exact zero_le
    exact hfinish w hm hbd x u u b s (hua.trans_lt hab) hxu hbefore hafter
