-- Prove2me | solution 1 for completedNaturalOriginalFutureJumpCountMeanV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:08:57.991641+00:00
-- url     : https://prove2.me/submissions/b4de1d82-bcb5-46c6-8c33-3d72fd765a6d

import Theorems.hex_47.hex_6c.Thm_tendsto_leftLimWithin_of_tendsto
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_8d.hex_59.Thm_Kyprianou_Ch04_pathJumpMeasureCountV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Theorems.hex_2e.hex_2f.Thm_completedNaturalFuturePathLawOnPastEventV1
import Theorems.hex_39.hex_62.Thm_intrinsicJumpCountProfilesTransferOfEqualRawPathLawV1
import Theorems.hex_da.hex_2f.Thm_intrinsicJumpCountAEMeasurableAllPathsV1
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

private theorem canonicalLeftLimitOfPositiveTimeShiftV1
    (X : NNReal → ℝ) (s u : NNReal) (hu : 0 < u)
    (h : Tendsto X (𝓝[<] (s+u)) (𝓝 (Function.leftLim X (s+u)))) :
    Function.leftLim (fun t => X (s+t) - X s) u =
      Function.leftLim X (s+u) - X s := by
  have hshift : Tendsto (fun t : NNReal => s+t) (𝓝[<] u) (𝓝[<] (s+u)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin (s := Iio u)] with r hr
           exact add_lt_add_right hr s⟩
  have hLim : Tendsto (fun t => X (s+t) - X s) (𝓝[<] u)
      (𝓝 (Function.leftLim X (s+u) - X s)) := (h.comp hshift).sub_const (X s)
  have hpos : Tendsto Real.toNNReal (𝓝[<] (u:ℝ)) (𝓝[<] u) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_real_toNNReal.tendsto (u:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      by_cases hr0 : 0 ≤ r
      · exact (Real.toNNReal_lt_iff_lt_coe hr0).2 hr
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge hr0)]
        exact hu
  letI hbot : (𝓝[<] (u:ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  letI hubot : (𝓝[<] u).NeBot := hpos.neBot
  have hEx : ∃ y : ℝ, Tendsto (fun t => X (s+t) - X s) (𝓝[<] u) (𝓝 y) := ⟨_,hLim⟩
  have hl := tendsto_leftLimWithin_of_tendsto (s := (univ : Set NNReal))
    (f := fun t => X (s+t) - X s) (a := u) (by simpa using hEx)
  unfold Function.leftLimWithin at hl
  rw [show Iio u ∩ (univ : Set NNReal) = Iio u from inter_univ _] at hl
  have hl' : Tendsto (fun t => X (s+t) - X s) (𝓝[<] u)
      (𝓝 (Function.leftLim (fun t => X (s+t) - X s) u)) := hl
  exact tendsto_nhds_unique hl' hLim


open MeasureTheory Set Kyprianou.Ch04
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem intrinsicJumpCountStrictFutureShiftV1
    {Ω : Type} (X L : NNReal → Ω → ℝ) (w : Ω) (s u : NNReal)
    (hx : Measurable (fun t => X t w)) (hl : Measurable (fun t => L t w))
    (B : Set ℝ) (hB : MeasurableSet B) :
    pathJumpMeasure X L w (Ioc (s : ℝ) ((s + u : NNReal) : ℝ) ×ˢ B) =
      pathJumpMeasure (fun t v => X (s + t) v - X s v) (fun t v => L (s + t) v - X s v) w
        (Ioc (0 : ℝ) (u : ℝ) ×ˢ B) := by
  let C (t : NNReal) := X t w - L t w
  have hShift : Measurable (fun t : NNReal => s + t) := measurable_const.add measurable_id
  rw [pathJumpMeasureCountV1 X L w hx hl _ (measurableSet_Ioc.prod hB),
    pathJumpMeasureCountV1 _ _ w ((hx.comp hShift).sub_const _) ((hl.comp hShift).sub_const _)
      _ (measurableSet_Ioc.prod hB)]
  let A : Set NNReal := {t | 0 < t ∧ X t w ≠ L t w ∧ ((t : ℝ), C t) ∈ Ioc (s : ℝ) ((s+u : NNReal) : ℝ) ×ˢ B}
  let D : Set NNReal := {t | 0 < t ∧ X (s+t) w ≠ L (s+t) w ∧ t ≤ u ∧ C (s+t) ∈ B}
  have he : ({t : NNReal | 0 < t ∧
      X (s+t) w - X s w ≠ L (s+t) w - X s w ∧
      ((t : ℝ), X (s+t) w - X s w - (L (s+t) w - X s w)) ∈ Ioc (0 : ℝ) (u : ℝ) ×ˢ B}) = D := by
    ext t
    simp only [D, C, mem_ofPred_eq, mem_prod, mem_Ioc, NNReal.coe_pos, NNReal.coe_le_coe]
    rw [show X (s+t) w - X s w - (L (s+t) w - X s w) = X (s+t) w - L (s+t) w by ring]
    have hne : (X (s + t) w - X s w ≠ L (s + t) w - X s w) ↔
        X (s + t) w ≠ L (s + t) w := by
      constructor <;> intro h he <;> apply h
      · rw [he]
      · linarith
    rw [hne]
    tauto
  rw [he]
  have hab (t : NNReal) : t ∈ D → s + t ∈ A := by
    intro ht
    refine ⟨(zero_le : 0 ≤ s).trans_lt (lt_add_of_pos_right s ht.1), ht.2.1, ?_⟩
    exact ⟨⟨by exact_mod_cast lt_add_of_pos_right s ht.1,
      by exact_mod_cast (show s+t ≤ s+u from add_le_add_right ht.2.2.1 s)⟩, ht.2.2.2⟩
  have hba (t : NNReal) (ht : t ∈ A) : t - s ∈ D := by
    have hst : s < t := by exact_mod_cast ht.2.2.1.1
    have htu : t ≤ s+u := by exact_mod_cast ht.2.2.1.2
    have hrec : s + (t - s) = t := add_tsub_cancel_of_le hst.le
    refine ⟨tsub_pos_of_lt hst, ?_, (tsub_le_iff_right).2 (by simpa [add_comm] using htu), ?_⟩
    · rw [hrec]; exact ht.2.1
    · rw [hrec]; exact ht.2.2.2
  let e : D ≃ A :=
    { toFun := fun t => ⟨s+t,hab t t.property⟩
      invFun := fun t => ⟨t-s,hba t t.property⟩
      left_inv := fun t => Subtype.ext (add_tsub_cancel_left s t)
      right_inv := fun t => Subtype.ext (add_tsub_cancel_of_le (by exact_mod_cast t.property.2.2.1.1.le)) }
  change (A.encard : ENNReal) = (D.encard : ENNReal)
  exact congrArg ENat.toENNReal (ENat.card_congr e.symm)


open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

private theorem restrictedCountLawImpliesWeightedMomentV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (A : Set Ω)
    (hA : MeasurableSet A) (K K' : Ω → ENNReal)
    (hK : AEMeasurable K P) (hK' : AEMeasurable K' P)
    (hLaw : (P.restrict A).map K = P A • P.map K') :
    (∫⁻ w, K w * A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
      (∫⁻ w, K' w ∂P) * P A := by
  have hI : (fun w => K w * A.indicator (fun _ => (1 : ENNReal)) w) = A.indicator K := by
    funext w
    by_cases hw : w ∈ A <;> simp [hw]
  rw [hI, lintegral_indicator hA]
  have hId : Measurable (fun p : ENNReal => p) := measurable_id
  calc
    _ = ∫⁻ p : ENNReal, p ∂((P.restrict A).map K) :=
      (lintegral_map' hId.aemeasurable hK.restrict).symm
    _ = ∫⁻ p : ENNReal, p ∂(P A • P.map K') := by rw [hLaw]
    _ = (∫⁻ p : ENNReal, p ∂(P.map K')) * P A := by rw [lintegral_smul_measure, smul_eq_mul, mul_comm]
    _ = _ := by rw [lintegral_map' hId.aemeasurable hK']

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P (fun t w => if t = 0 then 0 else X t w) F)
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hL : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t)
      (𝓝 (Function.leftLim (fun s => X s w) t)))
    (hL0 : ∀ w, Function.leftLim (fun s => X s w) 0 = X 0 w)
    (hmR : ∀ w, Measurable (fun t => X t w))
    (hmL : ∀ w, Measurable (fun t => Function.leftLim (fun s => X s w) t))
    (ν : Measure ℝ) [SigmaFinite ν]
    (hMean : ∀ C : Set (ℝ × ℝ), MeasurableSet C →
      (∫⁻ w, pathJumpMeasure X (fun t v => Function.leftLim (fun s => X s v) t) w C ∂P)
        = referenceIntensity ν C)
    (s u : NNReal) (B : Set ℝ) (hB : MeasurableSet B) (A : Set Ω) (hA : MeasurableSet[F s] A) :
    (∫⁻ w, pathJumpMeasure X (fun t v => Function.leftLim (fun s => X s v) t) w
      (Ioc (s : ℝ) ((s+u : NNReal) : ℝ) ×ˢ B) * A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
      referenceIntensity ν (Ioc (s : ℝ) ((s+u : NNReal) : ℝ) ×ˢ B) * P A := by
  let L (t : NNReal) (w : Ω) := Function.leftLim (fun r => X r w) t
  let U (w : Ω) (t : NNReal) := X (s+t) w - X s w
  let V (w : Ω) (t : NNReal) := X t w
  let Cs : Set (ℝ × ℝ) := Ioc (s : ℝ) ((s+u : NNReal) : ℝ) ×ˢ B
  let C0 : Set (ℝ × ℝ) := Ioc (0 : ℝ) (u : ℝ) ×ˢ B
  have hCs : MeasurableSet Cs := measurableSet_Ioc.prod hB
  have hC0 : MeasurableSet C0 := measurableSet_Ioc.prod hB
  have hMU : Measurable U := measurable_pi_lambda _ (fun t => (hX.1 (s+t)).sub (hX.1 s))
  have hMV : Measurable V := measurable_pi_lambda _ hX.1
  let valid (f : NNReal → ℝ) : Prop :=
    (∀ t, ContinuousWithinAt f (Ici t) t) ∧
    (∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t))) ∧ Function.leftLim f 0 = f 0
  have hVvalid (w : Ω) : valid (V w) := ⟨hR w,hL w,hL0 w⟩
  obtain ⟨w₀⟩ := (show Nonempty Ω from nonempty_of_isProbabilityMeasure P)
  have hCanon (w : Ω) (t : NNReal) (ht : 0 < t) : Function.leftLim (U w) t = L (s+t) w - X s w :=
    canonicalLeftLimitOfPositiveTimeShiftV1 (V w) s t ht (hL w _ ((zero_le : 0 ≤ s).trans_lt (lt_add_of_pos_right s ht)))
  have h0 (f : NNReal → ℝ) : Function.leftLim f 0 = f 0 := by
    simp [Function.leftLim, show (Iio 0 : Set NNReal) = ∅ by simp]
  have hUvalid (w : Ω) : valid (U w) := by
    refine ⟨?_,?_,h0 _⟩
    · intro t
      have hs : Tendsto (fun r : NNReal => s+r) (𝓝[Ici t] t) (𝓝[Ici (s+t)] (s+t)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨((continuous_const.add continuous_id).tendsto t).mono_left nhdsWithin_le_nhds,
            by filter_upwards [self_mem_nhdsWithin (s := Ici t)] with r hr
               exact Set.mem_Ici.mpr (add_le_add_right (Set.mem_Ici.mp hr) s)⟩
      exact ((show Tendsto (V w) (𝓝[Ici (s+t)] (s+t)) (𝓝 (X (s+t) w)) from hR w (s+t)).comp hs).sub_const (X s w)
    · intro t ht
      have hs : Tendsto (fun r : NNReal => s+r) (𝓝[<] t) (𝓝[<] (s+t)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨((continuous_const.add continuous_id).tendsto t).mono_left nhdsWithin_le_nhds,
            by filter_upwards [self_mem_nhdsWithin (s := Iio t)] with r hr
               exact Set.mem_Iio.mpr (add_lt_add_right (Set.mem_Iio.mp hr) s)⟩
      rw [hCanon w t ht]
      exact ((hL w (s+t) (lt_add_of_pos_right s ht |>.trans_le' (zero_le : 0 ≤ s))).comp hs).sub_const (X s w)
  let K (w : Ω) := pathJumpMeasure X L w Cs
  let K' (w : Ω) := pathJumpMeasure X L w C0
  let Ku (w : Ω) := pathJumpMeasure (fun t v => U v t) (fun t v => Function.leftLim (U v) t) w C0
  have hEq (w : Ω) : K w = Ku w := by
    have hshift : Measurable (fun t : NNReal => s+t) := measurable_const.add measurable_id
    have hmUl : Measurable (fun t => Function.leftLim (U w) t) := by
      have he : (fun t => Function.leftLim (U w) t) = fun t =>
          if t = 0 then U w 0 else L (s+t) w - X s w := by
        funext t
        by_cases ht : t=0
        · subst t; simp [h0]
        · simpa [ht] using hCanon w t (pos_iff_ne_zero.mpr ht)
      rw [he]
      exact Measurable.ite (measurableSet_singleton 0) measurable_const (((hmL w).comp hshift).sub_const _)
    rw [show K w = _ from intrinsicJumpCountStrictFutureShiftV1 X L w s u (hmR w) (hmL w) B hB]
    change pathJumpMeasure (fun t v => U v t) (fun t v => L (s+t) v-X s v) w C0 =
      pathJumpMeasure (fun t v => U v t) (fun t v => Function.leftLim (U v) t) w C0
    rw [pathJumpMeasureCountV1 _ _ w (((hmR w).comp hshift).sub_const _) (((hmL w).comp hshift).sub_const _) _ hC0,
      pathJumpMeasureCountV1 _ _ w (((hmR w).comp hshift).sub_const _) hmUl _ hC0]
    congr 2
    ext t
    by_cases ht : 0 < t <;> simp [ht,hCanon w t]
  have hmA : MeasurableSet A := F.le s A hA
  have hLaw := completedNaturalFuturePathLawOnPastEventV1 P F X hX hF s A hA
  have hStat := Kyprianou.Ch07.Bridges.stationaryWholeShiftedPathLaw P X hX s
  change (P.restrict A).map U = P A • P.map U at hLaw
  change P.map U = P.map V at hStat
  rw [hStat, ← Measure.map_smul] at hLaw
  have hgoodV : ∀ᵐ w ∂(P A • P), valid (V w) := Filter.Eventually.of_forall hVvalid
  have he := intrinsicJumpCountProfilesTransferOfEqualRawPathLawV1 (P.restrict A) (P A • P)
    valid ⟨V w₀,hVvalid w₀⟩ (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2)
    U V hMU hMV (Filter.Eventually.of_forall hUvalid) hgoodV hLaw (fun _ : Unit => C0) (fun _ => hC0)
  have hmL0 : Measurable (L 0) := by
    rw [show L 0 = X 0 from funext hL0]
    exact hX.1 0
  have hKin (C : Set (ℝ × ℝ)) (hC : MeasurableSet C) :
      AEMeasurable (fun w => pathJumpMeasure X L w C) P :=
    intrinsicJumpCountAEMeasurableAllPathsV1 P X L hX.1 hmL0 hR hL C hC
  have hExt (M : Measure Ω) (D : Ω → ENNReal) (hD : AEMeasurable D M) (S : Set ENNReal) (hS : MeasurableSet S) :
      (M.map (fun w (_ : Unit) => D w)) ((fun f : Unit → ENNReal => f ()) ⁻¹' S) = (M.map D) S := by
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_pi_lambda _ (fun _ => hD))
      (hS.preimage (measurable_pi_apply ())), Measure.map_apply_of_aemeasurable hD hS]
    rfl
  have hWeighted : (P.restrict A).map K = P A • P.map K' := by
    have hKr : AEMeasurable K (P.restrict A) := (hKin Cs hCs).restrict
    have hK's : AEMeasurable K' (P A • P) := by
      let h := hKin C0 hC0
      exact ⟨h.mk K',h.measurable_mk,Measure.ae_smul_measure h.ae_eq_mk (P A)⟩
    change (P.restrict A).map (fun w (_ : Unit) => Ku w) = (P A • P).map (fun w (_ : Unit) => K' w) at he
    simp_rw [← hEq] at he
    ext S hS
    have hh := congrArg (fun m : Measure (Unit → ENNReal) =>
      m ((fun f : Unit → ENNReal => f ()) ⁻¹' S)) he
    rw [hExt _ _ hKr S hS, hExt _ _ hK's S hS, Measure.map_smul] at hh
    exact hh
  change (∫⁻ w, K w * A.indicator (fun _ => (1 : ENNReal)) w ∂P) = referenceIntensity ν Cs * P A
  rw [restrictedCountLawImpliesWeightedMomentV1 P A hmA K K' (hKin Cs hCs) (hKin C0 hC0) hWeighted]
  change (∫⁻ w, pathJumpMeasure X L w C0 ∂P) * P A = referenceIntensity ν Cs * P A
  rw [hMean C0 hC0]
  congr 1
  have hSub (a b : ℝ) (ha : 0 ≤ a) : Ioc a b ∩ Ici (0 : ℝ) = Ioc a b :=
    inter_eq_left.mpr (fun _ ht => ha.trans ht.1.le)
  simp only [Cs,C0,referenceIntensity,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
    hSub 0 (u : ℝ) le_rfl,hSub (s : ℝ) ((s : ℝ) + (u : ℝ)) s.coe_nonneg,Real.volume_Ioc,
    NNReal.coe_add,add_sub_cancel_left,sub_zero]
