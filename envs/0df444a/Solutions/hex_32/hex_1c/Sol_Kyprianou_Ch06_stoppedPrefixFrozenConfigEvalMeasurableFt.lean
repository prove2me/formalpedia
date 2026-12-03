-- Prove2me | solution 1 for Kyprianou.Ch06.stoppedPrefixFrozenConfigEvalMeasurableFt
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T07:29:13.682767+00:00
-- url     : https://prove2.me/submissions/8de01600-a8d3-4f9b-a2a3-02014d9cce74

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
import Theorems.hex_0a.hex_11.Thm_Kyprianou_Ch06_Bridges_pointwiseCanonicalConfigurationMeasurableV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_eb.hex_c6.Def_stoppedPrefixPathX
import Definitions.hex_75.hex_e7.Def_stoppedPrefixPathL
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_4d.hex_d3.Thm_Kyprianou_Ch06_Bridges_shiftedStoppedCadlagV2
import Theorems.hex_ac.hex_85.Thm_Kyprianou_Ch06_Bridges_noContactStrictBelowBaselineV2
import Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
import Theorems.hex_d5.hex_1f.Thm_Kyprianou_Ch06_Bridges_inverseClockPlateauLevelV2
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem frozenPrefixMarksValidV8 {Ω : Type} (X : NNReal → Ω → ℝ)
    (L : NNReal → Ω → NNReal) (w : Ω) (T : NNReal)
    (hMon : Monotone (fun u => L u w)) (hSupp : HasLocalTimeSupportAtMaximum X L w)
    (hRt : ∀ u, ContinuousWithinAt (fun v => X v w) (Ici u) u)
    (hLt : ∀ u : NNReal, 0 < u → ∃ y : ℝ, Tendsto (fun v => X v w) (nhdsWithin u (Iio u)) (nhds y))
    (hBd : ∀ u, BddAbove ((fun v => X v w) '' Icc 0 u)) :
    ∀ s z, indexedExcursionDataV2 (stoppedPrefixPathX X T) (stoppedPrefixPathL L T) s w = some z →
      ValidExcursionMarkV2 z := by
  let Y := stoppedPrefixPathX X T
  let K := stoppedPrefixPathL L T
  have hM : Monotone (fun u => K u w) := by
    intro a b h
    exact add_le_add (hMon (min_le_min h le_rfl)) (tsub_le_tsub_right h _)
  have hK (u : NNReal) (hu : u ≤ T) : K u w = L u w := by
    simp [K,stoppedPrefixPathL,min_eq_left hu,tsub_eq_zero_of_le hu]
  have hK' (u : NNReal) (hu : T ≤ u) : K u w = L T w + (u-T) := by
    simp [K,stoppedPrefixPathL,min_eq_right hu]
  have hY (u : NNReal) (hu : u ≤ T) : Y u w = X u w := by
    simp [Y,stoppedPrefixPathX,min_eq_left hu]
  have hMax (u : NNReal) (hu : u ≤ T) : runningMaximum Y u w = runningMaximum X u w := by
    unfold runningMaximum
    congr 1
    ext a
    constructor <;> rintro ⟨v,hv,rfl⟩
    · exact ⟨v,hv,(hY v (hv.2.trans hu)).symm⟩
    · exact ⟨v,hv,hY v (hv.2.trans hu)⟩
  have hMaxMon (a b : NNReal) (hab : a ≤ b) : runningMaximum X a w ≤ runningMaximum X b w := by
    apply csSup_le
    · exact ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
    · rintro _ ⟨u,hu,rfl⟩
      exact le_csSup (hBd b) ⟨u,⟨hu.1,hu.2.trans hab⟩,rfl⟩
  intro s z hz
  let a := excursionInverseClockLeftV2 K s w
  let b := excursionInverseClockV2 K s w
  have hbfin : b ≠ ⊤ := by
    have hle : b ≤ ((T+(s+1) : NNReal) : WithTop NNReal) := by
      apply sInf_le
      refine ⟨T+(s+1),?_,rfl⟩
      change s < K (T+(s+1)) w
      rw [hK' _ le_self_add,add_tsub_cancel_left,← add_assoc]
      exact (show s ≤ L T w + s by rw [add_comm]; exact le_self_add).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hle
  let life := if b = ⊤ then ⊤ else ((b.untopD 0-a.untopD 0 : NNReal) : WithTop NNReal)
  let path (r : NNReal) :=
    if life ≠ ⊤ ∧ life.untopD 0 ≤ r then
      runningMaximum Y (b.untopD 0) w - runningMaximum Y (a.untopD 0) w
    else Y (a.untopD 0+r) w - runningMaximum Y (a.untopD 0) w
  change (if a < b then some (path,life,
    ⨆ r : {r : NNReal // 0 < r ∧ (r : WithTop NNReal) < life}, ENNReal.ofReal (-path r.1),
    if life = ⊤ then none else some (path (life.untopD 0)).toNNReal) else none) = some z at hz
  by_cases hab : a < b
  · rw [if_pos hab] at hz
    injection hz with he
    subst z
    obtain ⟨bv,hbv⟩ := WithTop.ne_top_iff_exists.mp hbfin
    obtain ⟨av,hav⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hab.trans_le le_top))
    change (bv : WithTop NNReal) = b at hbv
    change (av : WithTop NNReal) = a at hav
    have hab' : av < bv := WithTop.coe_lt_coe.mp (hav ▸ hbv ▸ hab)
    have hbt : bv ≤ T := by
      by_contra! hh
      have h := max_lt_iff.mpr ⟨hab',hh⟩
      obtain ⟨u,hu,hub⟩ := exists_between h
      obtain ⟨v,huv,hvb⟩ := exists_between hub
      have hPlateau (p : NNReal) (hp : av < p) (hq : p < bv) : K p w = s :=
        Bridges.inverseClockPlateauLevelV2 K w s p hM
          (by change a < _; rw [← hav,WithTop.coe_lt_coe]; exact hp)
          (by change _ < b; rw [← hbv,WithTop.coe_lt_coe]; exact hq)
      have htu : T < u := (le_max_right _ _).trans_lt hu
      have htv := htu.trans huv
      have heq := (hPlateau u ((le_max_left _ _).trans_lt hu) hub).trans
        (hPlateau v (((le_max_left _ _).trans_lt hu).trans huv) hvb).symm
      rw [hK' u htu.le,hK' v htv.le,add_left_cancel_iff] at heq
      have heq' := congrArg (fun x : NNReal => x + T) heq
      rw [tsub_add_cancel_of_le htu.le,tsub_add_cancel_of_le htv.le] at heq'
      exact huv.ne heq'
    have hat := hab'.le.trans hbt
    have hLife : life = ((bv-av : NNReal) : WithTop NNReal) := by
      simp only [life,← hav,← hbv,WithTop.coe_ne_top,if_false,WithTop.untopD_coe]
    have hLiff : life.untopD 0 = bv-av := by rw [hLife,WithTop.untopD_coe]
    have hlfin : life ≠ ⊤ := by rw [hLife]; exact WithTop.coe_ne_top
    have hPQ (q : NNReal) (hq : q < bv-av) : av+q < bv := by
      rw [add_comm]
      exact lt_tsub_iff_right.mp hq
    have hP : path = fun r =>
        if life ≠ ⊤ ∧ life.untopD 0 ≤ r then runningMaximum X bv w - runningMaximum X av w
        else X (av+r) w - runningMaximum X av w := by
      funext q
      unfold path
      rw [← hav,← hbv,WithTop.untopD_coe,WithTop.untopD_coe,hMax _ hat,hMax _ hbt]
      by_cases hq : bv-av ≤ q
      · have hp : life ≠ ⊤ ∧ life.untopD 0 ≤ q := ⟨hlfin,hLiff.symm ▸ hq⟩
        simp only [if_pos hp]
      · simp only [hlfin,hLiff,hq,not_false_eq_true,true_and,if_false,
          hY _ ((hPQ q (lt_of_not_ge hq)).le.trans hbt)]
    obtain ⟨hrc,hleft⟩ := Bridges.shiftedStoppedCadlagV2 (fun u => X u w) av
      (runningMaximum X av w) (runningMaximum X bv w - runningMaximum X av w)
      life hRt hLt
    refine ⟨?_,?_,?_,?_,rfl,?_⟩
    · change 0 < life
      rw [hLife]
      exact WithTop.coe_lt_coe.mpr (tsub_pos_of_lt hab')
    · intro r hr hr2
      change (r : WithTop NNReal) < life at hr2
      rw [hLife,WithTop.coe_lt_coe] at hr2
      have hrb := hPQ r hr2
      have hNo (v : NNReal) (hv : av < v) (hvr : v ≤ av+r) :
          X v w ≠ runningMaximum X v w := by
        obtain ⟨l,hal,hlv⟩ := exists_between hv
        obtain ⟨u,hvu,hub⟩ := exists_between (hvr.trans_lt hrb)
        have hp (p : NNReal) (hp : av < p) (hq : p < bv) : L p w = s := by
          rw [← hK p (hq.le.trans hbt)]
          exact Bridges.inverseClockPlateauLevelV2 K w s p hM
            (by change a < _; rw [← hav,WithTop.coe_lt_coe]; exact hp)
            (by change _ < b; rw [← hbv,WithTop.coe_lt_coe]; exact hq)
        exact Bridges.clockPlateauInteriorNoContactV2 X L w l v u s hlv hvu
          ⟨hp l hal (hlv.trans (hvr.trans_lt hrb)),hp u (hv.trans hvu) hub⟩ hSupp
      have hh := Bridges.noContactStrictBelowBaselineV2 X w av (av+r)
        (lt_add_of_pos_right _ hr) hRt hBd hNo
      change path r < 0
      have hn : ¬ (life ≠ ⊤ ∧ life.untopD 0 ≤ r) := by
        intro h
        exact hr2.not_ge (by simpa only [hLiff] using h.2)
      simp only [hP,if_neg hn]
      exact sub_neg.mpr hh
    · change ∀ r, ContinuousWithinAt path (Ici r) r
      rw [hP]
      exact hrc
    · change ∀ r : NNReal, 0 < r → ∃ y : ℝ, Tendsto path (nhdsWithin r (Iio r)) (nhds y)
      rw [hP]
      exact hleft
    · dsimp only
      rw [if_neg hlfin,if_neg hlfin]
      refine ⟨?_,rfl,?_⟩
      · have hp : life ≠ ⊤ ∧ life.untopD 0 ≤ life.untopD 0 := ⟨hlfin,le_rfl⟩
        simp only [hP,if_pos hp]
        exact sub_nonneg.mpr (hMaxMon av bv hab'.le)
      · intro r hr
        have hp : life ≠ ⊤ ∧ life.untopD 0 ≤ life.untopD 0 := ⟨hlfin,le_rfl⟩
        have hpr : life ≠ ⊤ ∧ life.untopD 0 ≤ r := ⟨hlfin,hr⟩
        simp only [hP,if_pos hp,if_pos hpr]
  · rw [if_neg hab] at hz
    cases hz


private theorem frozenPrefixConfigMeasurableV8
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X) (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Omega ℝ (F t) inferInstance (X t))
    (T : NNReal) :
    @Measurable Omega (Measure (NNReal × ExcursionMarkV2)) (F T) inferInstance
      (preterminalExcursionConfigurationV2 (stoppedPrefixPathX X T) (stoppedPrefixPathL L T)) := by
  let G : Set Omega := {w | X 0 w = 0 ∧
    (∀ u, ContinuousWithinAt (fun v => X v w) (Ici u) u ∧
      (u = 0 ∨ ∃ y : ℝ, Tendsto (fun v => X v w) (nhdsWithin u (Iio u)) (nhds y))) ∧
    Monotone (fun u => L u w) ∧ HasLocalTimeSupportAtMaximum X L w}
  have hFull : ∀ᵐ w ∂P, w ∈ G := by
    filter_upwards [hX.2.1, hX.2.2.2.2,hLocal.2.2.2.1] with w h0 hx hl
    exact ⟨h0,hx,hl.2.1,hl.2.2⟩
  have hNull : P Gᶜ = 0 := ae_iff.mp hFull
  have hBad (A : Set Omega) (hA : A ⊆ Gᶜ) : @MeasurableSet Omega (F T) A :=
    hComplete T A (measure_mono_null hA hNull)
  let phi := preterminalExcursionConfigurationV2 (stoppedPrefixPathX X T) (stoppedPrefixPathL L T)
  have hAdaptT (u : NNReal) (hu : u ≤ T) : @Measurable Omega ℝ (F T) inferInstance (X u) :=
    (hAdapted u).mono (hLocal.1.1 hu) le_rfl
  have hClockT (u : NNReal) (hu : u ≤ T) : @Measurable Omega NNReal (F T) inferInstance (L u) :=
    (hLocal.2.2.1 u).mono (hLocal.1.1 hu) le_rfl
  letI : MeasurableSpace Omega := F T
  have hG : MeasurableSet G := (hBad Gᶜ (Subset.rfl)).of_compl
  let Y (u : NNReal) (w : G) := stoppedPrefixPathX X T u w.val
  let K (u : NNReal) (w : G) := stoppedPrefixPathL L T u w.val
  have hy (u : NNReal) : Measurable (Y u) :=
    (hAdaptT (min u T) (min_le_right _ _)).comp measurable_subtype_coe
  have hk (u : NNReal) : Measurable (K u) :=
    (((hClockT (min u T) (min_le_right _ _))).comp measurable_subtype_coe).add_const _
  have hm (w : G) : Monotone (fun u => K u w) := by
    intro u v huv
    exact add_le_add (w.property.2.2.1 (min_le_min huv le_rfl)) (tsub_le_tsub_right huv _)
  have h0 (w : G) : Y 0 w = 0 := by
    simpa [Y,stoppedPrefixPathX] using w.property.1
  have hrc (w : G) (u : NNReal) : ContinuousWithinAt (fun v => Y v w) (Ici u) u := by
    change ContinuousWithinAt (fun v => X (min v T) w.val) (Ici u) u
    have hc : ContinuousWithinAt (fun v : NNReal => min v T) (Ici u) u :=
      (continuous_id.min continuous_const).continuousWithinAt
    have ht : Tendsto (fun v : NNReal => min v T) (nhdsWithin u (Ici u))
        (nhdsWithin (min u T) (Ici (min u T))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hc.tendsto,?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Ici u)] with v hv
      change u ≤ v at hv
      change min u T ≤ min v T
      exact min_le_min hv le_rfl
    exact ((w.property.2.1 (min u T)).1).tendsto.comp ht
  have hBd (w : G) (u : NNReal) : BddAbove ((fun v => X v w.val) '' Icc 0 u) := by
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun v => X v w.val) (fun v => (w.property.2.1 v).1) (fun v => by
        rcases (w.property.2.1 v).2 with h | h
        · subst v
          exact ⟨X 0 w.val,by simp⟩
        · exact h) u
    exact ⟨b,fun y ⟨r,hh,hey⟩ => hey ▸ hb ⟨⟨r,hh⟩,rfl⟩⟩
  have hB (w : G) (u : NNReal) : BddAbove ((fun v => Y v w) '' Icc 0 u) := by
    obtain ⟨b,hb⟩ := hBd w u
    refine ⟨b,?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact hb ⟨min r T,⟨zero_le,(min_le_left r T).trans hr.2⟩,rfl⟩
  have hv (w : G) (s : NNReal) (z : ExcursionMarkDataV2)
      (hz : indexedExcursionDataV2 Y K s w = some z) : ValidExcursionMarkV2 z := by
    apply frozenPrefixMarksValidV8 X L w.val T w.property.2.2.1 w.property.2.2.2
      (fun v => (w.property.2.1 v).1) (fun v hv => ((w.property.2.1 v).2).resolve_left hv.ne')
      (hBd w) s z
    exact hz
  have hOn : Measurable (preterminalExcursionConfigurationV2 Y K) :=
    (Bridges.pointwiseCanonicalConfigurationMeasurableV2 Y K hy hk hm h0 hrc hB hv).2.2
  intro A hA
  have hOnA : MeasurableSet (Subtype.val '' ((preterminalExcursionConfigurationV2 Y K) ⁻¹' A)) :=
    (MeasurableEmbedding.subtype_coe hG).measurableSet_image.mpr (hOn hA)
  have hOffA : MeasurableSet (phi ⁻¹' A \ G) := hBad _ (fun _ h => h.2)
  have hEq : phi ⁻¹' A =
      Subtype.val '' ((preterminalExcursionConfigurationV2 Y K) ⁻¹' A) ∪ (phi ⁻¹' A \ G) := by
    ext w
    constructor
    · intro hw
      by_cases hwG : w ∈ G
      · exact Or.inl ⟨⟨w,hwG⟩,hw,rfl⟩
      · exact Or.inr ⟨hw,hwG⟩
    · rintro (⟨v,hv,rfl⟩ | ⟨hv,_⟩)
      · exact hv
      · exact hv
  change MeasurableSet (phi ⁻¹' A)
  rw [hEq]
  exact hOnA.union hOffA


theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hMarked : IsIndependentlyMarkedMaximumClock P X L)
    (t : NNReal)
    (S : Set (NNReal × ExcursionMarkV2))
    (hS : MeasurableSet S) :
    @Measurable Omega ENNReal (F t) inferInstance
      (fun w => preterminalExcursionConfigurationV2
        (stoppedPrefixPathX X t) (stoppedPrefixPathL L t) w S) := by
  exact (Measure.measurable_coe hS).comp (frozenPrefixConfigMeasurableV8 P X F L hX hLocal hComplete hAdapted t)
