-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.exponentialEpochFactorSupportV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:14:40.485007+00:00
-- url     : https://prove2.me/submissions/6ad8b9e1-baa3-4bed-b139-13288923787b

import Theorems.hex_df.hex_10.Thm_Kyprianou_Ch06_Bridges_exponentialClockSmallPathPositiveProbabilityV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (e g : Omega → NNReal)
    (hX : IsRealLevyProcess P X) (he : Measurable e)
    (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i})
    (hpos : AEMeasurable (fun w => (g w,runningMaximum X (e w) w)) P)
    (hneg : AEMeasurable (fun w => (e w-g w,X (e w) w-runningMaximum X (e w) w)) P) :
    let mu := P.map (fun w => (g w,runningMaximum X (e w) w))
    let nu := P.map (fun w => (e w-g w,X (e w) w-runningMaximum X (e w) w))
    IsProbabilityMeasure mu ∧ IsProbabilityMeasure nu ∧
      mu {z | 0 ≤ z.2} = 1 ∧ nu {z | z.2 ≤ 0} = 1 ∧
      (∀ eps : Real, 0 < eps → 0 < mu {z | |z.2| < eps}) ∧
      (∀ eps : Real, 0 < eps → 0 < nu {z | |z.2| < eps}) := by
  dsimp only
  let H := fun w => runningMaximum X (e w) w
  have hb : ∀ᵐ w ∂P, BddAbove ((fun t => X t w) '' Icc 0 (e w)) := by
    filter_upwards [hX.2.2.2.2] with w hw
    have hl (t : NNReal) : ∃ x : Real,
        Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (nhds x) := by
      by_cases ht : t = 0
      · subst t
        exact ⟨0,by simp⟩
      · exact (hw t).2.resolve_left ht
    have h := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun t => X t w) (fun t => (hw t).1.tendsto) hl (e w)
    convert h using 1
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u.val,u.property,rfl⟩
  have hsign : ∀ᵐ w ∂P, 0 ≤ H w ∧ X (e w) w ≤ H w := by
    filter_upwards [hb,hX.2.1] with w hw hz
    change 0 ≤ sSup ((fun t => X t w) '' Icc 0 (e w)) ∧
      X (e w) w ≤ sSup ((fun t => X t w) '' Icc 0 (e w))
    refine ⟨?_,le_csSup hw ⟨e w,⟨zero_le,le_rfl⟩,rfl⟩⟩
    rw [← hz]
    exact le_csSup hw ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  have hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t :=
    hX.2.2.2.2.mono fun w hw t => (hw t).1
  have hsmall (eps : Real) (hε : 0 < eps) :
      0 < P {w | ∀ t : NNReal, t ≤ e w → |X t w| ≤ eps/3} :=
    Bridges.exponentialClockSmallPathPositiveProbabilityV2 P X e hX.1 he
      hX.2.1 hr p hp hExp hind (TopologicalSpace.denseSeq NNReal)
      (TopologicalSpace.denseRange_denseSeq NNReal) (eps/3) (by linarith)
  have hbounds (eps : Real) (hε : 0 < eps) :
      ∀ᵐ w ∂P, (∀ t : NNReal, t ≤ e w → |X t w| ≤ eps/3) →
        |H w| < eps ∧ |X (e w) w-H w| < eps := by
    filter_upwards [hsign] with w hw hs
    have hH : H w ≤ eps/3 := by
      change sSup ((fun t => X t w) '' Icc 0 (e w)) ≤ eps/3
      have hne : ((fun t => X t w) '' Icc 0 (e w)).Nonempty :=
        ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
      apply csSup_le hne
      rintro _ ⟨t,ht,rfl⟩
      exact (le_abs_self _).trans (hs t ht.2)
    rw [abs_of_nonneg hw.1,abs_of_nonpos (sub_nonpos.mpr hw.2)]
    have ht := (abs_le.mp (hs (e w) le_rfl)).1
    constructor <;> linarith
  refine ⟨Measure.isProbabilityMeasure_map hpos,Measure.isProbabilityMeasure_map hneg,
    ?_,?_,?_,?_⟩
  · rw [Measure.map_apply_of_aemeasurable hpos (measurableSet_le measurable_const measurable_snd)]
    have h : (fun w => (g w,H w)) ⁻¹' {z : NNReal × Real | 0 ≤ z.2} =ᵐ[P] univ := by
      filter_upwards [hsign] with w hw
      exact propext ⟨fun _ => mem_univ w,fun _ => hw.1⟩
    rw [measure_congr h,measure_univ]
  · rw [Measure.map_apply_of_aemeasurable hneg (measurableSet_le measurable_snd measurable_const)]
    have h : (fun w => (e w-g w,X (e w) w-H w)) ⁻¹' {z : NNReal × Real | z.2 ≤ 0} =ᵐ[P] univ := by
      filter_upwards [hsign] with w hw
      exact propext ⟨fun _ => mem_univ w,fun _ => sub_nonpos.mpr hw.2⟩
    rw [measure_congr h,measure_univ]
  · intro eps hε
    rw [Measure.map_apply_of_aemeasurable hpos
      (measurableSet_lt measurable_snd.abs measurable_const)]
    apply (hsmall eps hε).trans_le
    apply measure_mono_ae
    filter_upwards [hbounds eps hε] with w hw hs
    exact (hw hs).1
  · intro eps hε
    rw [Measure.map_apply_of_aemeasurable hneg
      (measurableSet_lt measurable_snd.abs measurable_const)]
    apply (hsmall eps hε).trans_le
    apply measure_mono_ae
    filter_upwards [hbounds eps hε] with w hw hs
    exact (hw hs).2
