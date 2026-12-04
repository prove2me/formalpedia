-- Prove2me | solution 1 for rogozinStableClockMaximumScalingViaRawKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:09:55.067076+00:00
-- url     : https://prove2.me/submissions/e65197c7-bf69-4ff3-b5b7-10d528f0cd32

import Theorems.hex_3e.hex_03.Thm_rogozinRawPathClockMaximumMeasurableV1
import Theorems.hex_f6.hex_82.Thm_rogozinStrictStableWholePathScalingV1
import Mathlib
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false


private lemma rbMapProd {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] (P : Measure Ω) [IsProbabilityMeasure P]
    (u : Ω → A) (v : Ω → B) (hu : Measurable u) (hv : Measurable v)
    (hI : IndepFun u v P) :
    P.map (fun w => (u w,v w)) = (P.map u).prod (P.map v) := by
  let _ : IsProbabilityMeasure (P.map u) := Measure.isProbabilityMeasure_map hu.aemeasurable
  let _ : IsProbabilityMeasure (P.map v) := Measure.isProbabilityMeasure_map hv.aemeasurable
  symm
  apply Measure.prod_eq
  intro S T hS hT
  rw [Measure.map_apply (hu.prodMk hv) (hS.prod hT),
      Measure.map_apply hu hS, Measure.map_apply hv hT]
  exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hI) S T hS hT

/-- Indistinguishable raw laws may be transferred at a shared independent clock
after applying a deterministic time dilation or amplitude dilation. -/
private theorem rbScalePair {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (hXm : ∀ t, Measurable (X t))
    (a : NNReal) (c : ℝ) (e : Ω → NNReal) (he : Measurable e)
    (hInd : IndepFun e (fun w t => X t w) P)
    (hStablePath : P.map (fun w t => X (a*t) w) =
      P.map (fun w t => c*X t w)) :
    P.map (fun w => (e w,fun t => X (a*t) w)) =
      P.map (fun w => (e w,fun t => c*X t w)) := by
  let U : (NNReal → ℝ) → (NNReal → ℝ) := fun f t => f (a*t)
  let V : (NNReal → ℝ) → (NNReal → ℝ) := fun f t => c * f t
  have hu : Measurable U := measurable_pi_iff.mpr (fun t => measurable_pi_apply (a*t))
  have hv : Measurable V := measurable_pi_iff.mpr (fun t => measurable_const.mul (measurable_pi_apply t))
  have hY : IndepFun e (fun w t => X (a*t) w) P :=
    hInd.comp measurable_id hu
  have hZ : IndepFun e (fun w t => c * X t w) P :=
    hInd.comp measurable_id hv
  have hMY : Measurable (fun w t => X (a*t) w) := measurable_pi_iff.mpr (fun t => hXm (a*t))
  have hMZ : Measurable (fun w t => c*X t w) :=
    measurable_pi_iff.mpr (fun t => measurable_const.mul (hXm t))
  calc
    _ = (P.map e).prod (P.map (fun w t => X (a*t) w)) := rbMapProd P e _ he hMY hY
    _ = (P.map e).prod (P.map (fun w t => c*X t w)) := by rw [hStablePath]
    _ = _ := (rbMapProd P e _ he hMZ hZ).symm



private lemma rbBdd {f : NNReal → ℝ}
    (h : ∀ t : NNReal, ContinuousWithinAt f (Ici t) t ∧
      (t = 0 ∨ ∃ l : ℝ, Tendsto f (𝓝[Iio t] t) (𝓝 l))) (t : NNReal) :
    BddAbove (f '' Iic t) := by
  have hLeft (t : NNReal) : ∃ l : ℝ, Tendsto f (𝓝[Iio t] t) (𝓝 l) := by
    rcases (h t).2 with e | hl
    · subst t
      refine ⟨0,?_⟩
      have he : Iio (0:NNReal) = ∅ := by ext r; simp
      rw [he,nhdsWithin_empty]
      exact tendsto_bot
    · exact hl
  have b := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f
    (fun s => (h s).1) hLeft t
  have he : range (fun s : Icc (0:NNReal) t => f s.1) = f '' Iic t := by
    ext y
    constructor
    · rintro ⟨⟨s,hs⟩, rfl⟩
      exact mem_image_of_mem _ hs.2
    · rintro ⟨s,hs,rfl⟩
      exact ⟨⟨s,zero_le,hs⟩,rfl⟩
  rwa [he] at b

private lemma rbSpaceMaximum {Ω : Type} (X : NNReal → Ω → ℝ)
    (c : ℝ) (hc : 0 < c) (t : NNReal) (w : Ω)
    (hB : BddAbove ((fun s => X s w) '' Iic t)) :
    runningMaximum (fun s w => c*X s w) t w = c*runningMaximum X t w := by
  unfold runningMaximum
  have he : Icc (0:NNReal) t = Iic t := by ext x; simp
  rw [he]
  have hB' : BddAbove ((fun s => c * X s w) '' Iic t) := by
    obtain ⟨b,hb⟩ := hB
    refine ⟨c*b,?_⟩
    rintro y ⟨s,hs,rfl⟩
    exact mul_le_mul_of_nonneg_left (hb (mem_image_of_mem _ hs)) hc.le
  have hmem : (0:NNReal) ∈ Iic t := mem_Iic.mpr zero_le
  have hnz : ((fun s : NNReal => c*X s w) '' Iic t).Nonempty :=
    ⟨_,mem_image_of_mem _ hmem⟩
  have hnx : ((fun s : NNReal => X s w) '' Iic t).Nonempty :=
    ⟨_,mem_image_of_mem _ hmem⟩
  refine le_antisymm ?_ ?_
  · apply csSup_le hnz
    rintro y ⟨s,hs,rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hB (mem_image_of_mem _ hs)) hc.le
  · rw [mul_comm, ← le_div_iff₀ hc]
    apply csSup_le hnx
    rintro y ⟨s,hs,rfl⟩
    rw [le_div_iff₀ hc,mul_comm]
    exact le_csSup hB' (mem_image_of_mem _ hs)


theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ) (alpha : ℝ)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ)^(1/alpha)) * X 1 w ∈ B})
    (e : Ω → NNReal) (he : Measurable e) (hInd : IndepFun e (fun w t => X t w) P)
    (a : NNReal) (ha : 0 < a) :
    P.map (fun w => runningMaximum X (a*e w) w) =
      P.map (fun w => ((a:ℝ)^(1/alpha)) * runningMaximum X (e w) w) := by
  obtain ⟨G,hG,hExact⟩ := rogozinRawPathClockMaximumMeasurableV1
  let c := ((a:ℝ)^(1/alpha))
  have hc : 0 < c := Real.rpow_pos_of_pos (by exact_mod_cast ha) _
  let Y (t : NNReal) (w : Ω) := X (a*t) w
  let Z (t : NNReal) (w : Ω) := c*X t w
  have hY (t : NNReal) : Measurable (Y t) := hX.1 _
  have hZ (t : NNReal) : Measurable (Z t) := measurable_const.mul (hX.1 _)
  have hPair := rbScalePair P X hX.1 a c e he hInd
    (rogozinStrictStableWholePathScalingV1 P X alpha hX hStable a ha)
  have hN (w : Ω) (h0 : X 0 w = 0) (t : NNReal)
      (hb : BddAbove ((fun u => X u w) '' Iic t)) : 0 ≤ runningMaximum X t w := by
    rw [runningMaximum,show Icc (0:NNReal) t = Iic t by ext u; simp,← h0]
    exact le_csSup hb (mem_image_of_mem _ (mem_Iic.mpr zero_le))
  have hyrel (w : Ω) (t : NNReal) :
      ((fun s => Y s w) '' Iic t) = ((fun s => X s w) '' Iic (a*t)) := by
    ext z
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact mem_image_of_mem _ (mem_Iic.mpr (mul_le_mul_of_nonneg_left (mem_Iic.mp hs) ha.le))
    · rintro ⟨r,hr,rfl⟩
      refine ⟨r/a,mem_Iic.mpr ((div_le_iff₀ ha).mpr ?_),?_⟩
      · simpa only [mul_comm] using (mem_Iic.mp hr)
      · change X (a*(r/a)) w = _
        rw [show a*(r/a)=r by field_simp [ha.ne']]
  have hy : (fun w => (G (e w,fun s => Y s w)).toReal) =ᵐ[P]
      (fun w => runningMaximum X (a*e w) w) := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w h0 hw
    have hyR (s : NNReal) : ContinuousWithinAt (fun t => Y t w) (Ici s) s := by
      apply (hw (a*s)).1.comp (continuous_const.mul continuous_id).continuousWithinAt
      intro u hu
      exact mem_Ici.mpr (mul_le_mul_of_nonneg_left (mem_Ici.mp hu) ha.le)
    have hb := rbBdd hw (a*e w)
    rw [hExact (e w) (fun s => Y s w) hyR ((hyrel w (e w)).symm ▸ hb),hyrel w (e w)]
    change _ = sSup ((fun s => X s w) '' Icc 0 (a*e w))
    rw [show Icc (0:NNReal) (a*e w) = Iic (a*e w) by ext u; simp]
    apply ENNReal.toReal_ofReal
    exact (by simpa [runningMaximum,show Icc (0:NNReal) (a*e w) = Iic (a*e w) by ext u; simp]
      using hN w h0 _ hb)
  have hz : (fun w => (G (e w,fun s => Z s w)).toReal) =ᵐ[P]
      (fun w => c*runningMaximum X (e w) w) := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w h0 hw
    have hzR (s : NNReal) : ContinuousWithinAt (fun t => Z t w) (Ici s) s :=
      continuousWithinAt_const.mul (hw s).1
    have hb := rbBdd hw (e w)
    have hb' : BddAbove ((fun s => Z s w) '' Iic (e w)) := by
      obtain ⟨b,hb⟩ := hb
      refine ⟨c*b,?_⟩
      rintro y ⟨s,hs,rfl⟩
      exact mul_le_mul_of_nonneg_left (hb (mem_image_of_mem _ hs)) hc.le
    have hZMax : sSup ((fun s => Z s w) '' Iic (e w)) = c*runningMaximum X (e w) w := by
      simpa only [runningMaximum,show Icc (0:NNReal) (e w) = Iic (e w) by ext u; simp]
        using rbSpaceMaximum X c hc (e w) w hb
    rw [hExact (e w) (fun s => Z s w) hzR hb',hZMax,ENNReal.toReal_ofReal (mul_nonneg hc.le (hN w h0 _ hb))]
  have hY' : Measurable (fun w => (e w,fun s => Y s w)) := he.prodMk (measurable_pi_iff.mpr hY)
  have hZ' : Measurable (fun w => (e w,fun s => Z s w)) := he.prodMk (measurable_pi_iff.mpr hZ)
  have hEq := congrArg (fun M : Measure (NNReal × (NNReal → ℝ)) =>
    M.map (fun p => (G p).toReal)) hPair
  rw [Measure.map_map hG.ennreal_toReal hY',Measure.map_map hG.ennreal_toReal hZ'] at hEq
  change P.map (fun w => (G (e w,fun s => Y s w)).toReal) =
    P.map (fun w => (G (e w,fun s => Z s w)).toReal) at hEq
  rw [Measure.map_congr hy,Measure.map_congr hz] at hEq
  exact hEq
