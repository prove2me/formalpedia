-- Prove2me | solution 1 for intrinsicJumpCountProfilesTransferOfEqualRawPathLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:29:54.101717+00:00
-- url     : https://prove2.me/submissions/7d5d67e3-9d3e-4d4a-b927-97e9cd8310fd

import Theorems.hex_04.hex_0f.Thm_traceSubtypeLawEqOfAmbientMapLawEqV1
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_b6.hex_e9.Thm_adaptedGenuineLeftLimitStronglyPredictableV1
import Theorems.hex_2e.hex_ed.Thm_MeasureTheory_Filtration_predictable_le_prod
import Theorems.hex_39.hex_08.Thm_nullMeasurableSectionEncardThresholdV1
import Theorems.hex_8d.hex_59.Thm_Kyprianou_Ch04_pathJumpMeasureCountV1
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

private theorem intrinsicJumpCountThresholdNullMeasurableV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (X L : NNReal → Ω → ℝ)
    (hm : ∀ t : NNReal, Measurable (X t)) (hm0 : Measurable (L 0))
    (hr : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hl : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w)))
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (n : ℕ) :
    NullMeasurableSet {w : Ω |
      (n : ENNReal) ≤ Kyprianou.Ch04.pathJumpMeasure X L w B} P := by
  let F : Filtration NNReal (inferInstance : MeasurableSpace Ω) :=
    Filtration.const NNReal inferInstance le_rfl
  have hX := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X hm hr
  have hL' : IsStronglyPredictable F L := adaptedGenuineLeftLimitStronglyPredictableV1
    F X L (fun t => (hm t).stronglyMeasurable) hm0.stronglyMeasurable hl
  have hLpre : StronglyMeasurable[F.predictable] (fun p : NNReal × Ω => L p.1 p.2) := hL'
  have hL : Measurable (fun p : NNReal × Ω => L p.1 p.2) :=
    hLpre.measurable.mono F.predictable_le_prod le_rfl
  let D : Set (NNReal × Ω) := {p | 0 < p.1 ∧ X p.1 p.2 ≠ L p.1 p.2 ∧
    ((p.1 : ℝ), X p.1 p.2 - L p.1 p.2) ∈ B}
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_eq_fun hX hL).compl.inter
        (hB.preimage ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk (hX.sub hL))))
  have hn := nullMeasurableSectionEncardThresholdV1 P D hD n
  have he : {w : Ω | (n : ENNReal) ≤ Kyprianou.Ch04.pathJumpMeasure X L w B} =
      {w : Ω | (n : ENat) ≤ {t : NNReal | (t,w) ∈ D}.encard} := by
    ext w
    have hsub : Measurable (fun t : NNReal => (t,w)) := measurable_id.prodMk measurable_const
    have hMX : Measurable (fun t => X t w) := hX.comp hsub
    have hML : Measurable (fun t => L t w) := hL.comp hsub
    rw [mem_ofPred_eq, mem_ofPred_eq,
      Kyprianou.Ch04.pathJumpMeasureCountV1 X L w hMX hML B hB]
    change (n : ENNReal) ≤ ↑({t : NNReal | (t,w) ∈ D}.encard) ↔ _
    rw [← ENat.toENNReal_coe, ENat.toENNReal_le]
  rw [he]
  exact hn

private theorem intrinsicJumpCountAEMeasurableAllPathsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (X L : NNReal → Ω → ℝ)
    (hm : ∀ t : NNReal, Measurable (X t)) (hm0 : Measurable (L 0))
    (hr : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hl : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w)))
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    AEMeasurable (fun w : Ω => Kyprianou.Ch04.pathJumpMeasure X L w B) P := by
  classical
  let F : Filtration NNReal (inferInstance : MeasurableSpace Ω) :=
    Filtration.const NNReal inferInstance le_rfl
  have hX := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X hm hr
  have hL' : IsStronglyPredictable F L := adaptedGenuineLeftLimitStronglyPredictableV1
    F X L (fun t => (hm t).stronglyMeasurable) hm0.stronglyMeasurable hl
  have hLpre : StronglyMeasurable[F.predictable] (fun p : NNReal × Ω => L p.1 p.2) := hL'
  have hL : Measurable (fun p : NNReal × Ω => L p.1 p.2) :=
    hLpre.measurable.mono F.predictable_le_prod le_rfl
  let C (w : Ω) := Kyprianou.Ch04.pathJumpMeasure X L w B
  let Fn (n : ℕ) (w : Ω) := if (n : ENNReal) ≤ C w then (n : ENNReal) else 0
  have hpart (n : ℕ) : AEMeasurable (Fn n) P := by
    let D : Set Ω := {w | (n : ENNReal) ≤ C w}
    have hD : NullMeasurableSet D P := intrinsicJumpCountThresholdNullMeasurableV1 P X L hm hm0 hr hl B hB n
    have hf : Measurable ((toMeasurable P D).indicator (fun _ => (n : ENNReal))) :=
      measurable_const.indicator (measurableSet_toMeasurable P D)
    apply hf.aemeasurable.congr
    filter_upwards [hD.toMeasurable_ae_eq] with w hw
    have hw' : w ∈ toMeasurable P D ↔ w ∈ D := Iff.of_eq hw
    by_cases hmem : w ∈ D
    · rw [Set.indicator_of_mem (hw'.mpr hmem)]
      exact (if_pos hmem).symm
    · rw [Set.indicator_of_notMem (fun h => hmem (hw'.mp h))]
      exact (if_neg hmem).symm
  have hEq (w : Ω) : (⨆ n, Fn n w) = C w := by
    have hsub : Measurable (fun t : NNReal => (t,w)) := measurable_id.prodMk measurable_const
    obtain ⟨k,hk⟩ : ∃ k : ENat, C w = (k : ENNReal) :=
      ⟨_,Kyprianou.Ch04.pathJumpMeasureCountV1 X L w (hX.comp hsub) (hL.comp hsub) B hB⟩
    change (⨆ n : ℕ, if (n : ENNReal) ≤ C w then (n : ENNReal) else 0) = C w
    rw [hk]
    by_cases hkTop : k = ⊤
    · rw [hkTop, ENat.toENNReal_top]
      simpa using (ENNReal.iSup_natCast)
    · have hfin : (k.toNat : ENNReal) = (k : ENNReal) := by
        rw [← ENat.toENNReal_coe, ENat.natCast_toNat hkTop]
      apply le_antisymm
      · exact iSup_le (fun n => by split_ifs with hn; exacts [hn, zero_le])
      · exact le_iSup_of_le k.toNat (by rw [if_pos hfin.le, hfin])
  exact (AEMeasurable.iSup hpart).congr (Filter.Eventually.of_forall hEq)

private theorem intrinsicJumpCountProfilesOfEqualCadlagPathLawsV1
    {Ω Ξ I : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Countable I]
    (P : Measure Ω) (Q : Measure Ξ) [IsFiniteMeasure P]
    (valid : (NNReal → ℝ) → Prop)
    (hRight : ∀ f, valid f → ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ f, valid f → ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t)))
    (hZero : ∀ f, valid f → Function.leftLim f 0 = f 0)
    (X : Ω → Subtype valid) (Y : Ξ → Subtype valid)
    (hmX : Measurable X) (hmY : Measurable Y)
    (hRaw : P.map (fun w => (X w : NNReal → ℝ)) =
      Q.map (fun v => (Y v : NNReal → ℝ)))
    (B : I → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i)) :
    P.map (fun w i => Kyprianou.Ch04.pathJumpMeasure
      (fun t v => X v |>.val t) (fun t v => Function.leftLim (X v).val t) w (B i)) =
    Q.map (fun w i => Kyprianou.Ch04.pathJumpMeasure
      (fun t v => Y v |>.val t) (fun t v => Function.leftLim (Y v).val t) w (B i)) := by
  let K (w : Subtype valid) (i : I) := Kyprianou.Ch04.pathJumpMeasure
    (fun t (v : Subtype valid) => v.val t)
    (fun t (v : Subtype valid) => Function.leftLim v.val t) w (B i)
  have hLaw : P.map X = Q.map Y :=
    traceSubtypeLawEqOfAmbientMapLawEqV1 P Q valid X Y hmX hmY hRaw
  have hEval (t : NNReal) : Measurable (fun w : Subtype valid => w.val t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  have hLzero : Measurable (fun w : Subtype valid => Function.leftLim w.val 0) := by
    have he : (fun w : Subtype valid => Function.leftLim w.val 0) =
        (fun w : Subtype valid => w.val 0) := funext fun w => hZero w.val w.property
    rw [he]
    exact hEval 0
  letI : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  have hK : AEMeasurable K (P.map X) := by
    apply aemeasurable_pi_lambda
    intro i
    exact intrinsicJumpCountAEMeasurableAllPathsV1 (P.map X) _ _ hEval hLzero
      (fun v => hRight v.val v.property) (fun v => hLeft v.val v.property) (B i) (hB i)
  have hK' : AEMeasurable K (Q.map Y) := hLaw ▸ hK
  change P.map (K ∘ X) = Q.map (K ∘ Y)
  ext A hA
  rw [Measure.map_apply_of_aemeasurable (hK.comp_measurable hmX) hA,
    Measure.map_apply_of_aemeasurable (hK'.comp_measurable hmY) hA]
  change P (X ⁻¹' (K ⁻¹' A)) = Q (Y ⁻¹' (K ⁻¹' A))
  rw [← Measure.map_apply₀ hmX.aemeasurable (hK.nullMeasurable hA),
    ← Measure.map_apply₀ hmY.aemeasurable (hK'.nullMeasurable hA), hLaw]

theorem solution
    {Ω Ξ I : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Countable I]
    (P : Measure Ω) (Q : Measure Ξ) [IsFiniteMeasure P]
    (valid : (NNReal → ℝ) → Prop) (v₀ : Subtype valid)
    (hRight : ∀ f, valid f → ∀ t, ContinuousWithinAt f (Ici t) t)
    (hLeft : ∀ f, valid f → ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t)))
    (hZero : ∀ f, valid f → Function.leftLim f 0 = f 0)
    (X : Ω → NNReal → ℝ) (Y : Ξ → NNReal → ℝ)
    (hmX : Measurable X) (hmY : Measurable Y)
    (hP : ∀ᵐ w ∂P, valid (X w)) (hQ : ∀ᵐ w ∂Q, valid (Y w))
    (hRaw : P.map X = Q.map Y)
    (B : I → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i)) :
    P.map (fun w i => Kyprianou.Ch04.pathJumpMeasure
      (fun t v => X v t) (fun t v => Function.leftLim (X v) t) w (B i)) =
    Q.map (fun w i => Kyprianou.Ch04.pathJumpMeasure
      (fun t v => Y v t) (fun t v => Function.leftLim (Y v) t) w (B i)) := by
  classical
  have gate {A : Type} [MeasurableSpace A] (μ : Measure A) (U : A → NNReal → ℝ)
      (hU : Measurable U) (hv : ∀ᵐ w ∂μ, valid (U w)) :
      ∃ Z : A → Subtype valid, Measurable Z ∧ (fun w => (Z w).val) =ᵐ[μ] U := by
    obtain ⟨S,hS,hmS,hvS⟩ := hv.exists_measurable_mem
    letI : DecidablePred (fun w : A => w ∈ S) := Classical.decPred _
    let Z (w : A) : Subtype valid := if hw : w ∈ S then ⟨U w,hvS w hw⟩ else v₀
    have hval : (fun w => (Z w).val) = S.piecewise U (fun _ => v₀.val) := by
      funext w
      by_cases hw : w ∈ S <;> simp [Z,piecewise,hw]
    have hZ : Measurable Z := by
      have h : Measurable (fun w => (Z w).val) := by
        rw [hval]
        exact Measurable.piecewise hmS hU measurable_const
      exact h.subtype_mk
    exact ⟨Z,hZ,by filter_upwards [hS] with w hw; simp [Z,hw]⟩
  obtain ⟨U,hmU,hU⟩ := gate P X hmX hP
  obtain ⟨V,hmV,hV⟩ := gate Q Y hmY hQ
  have he : P.map (fun w => (U w : NNReal → ℝ)) =
      Q.map (fun w => (V w : NNReal → ℝ)) := by
    rw [Measure.map_congr hU, Measure.map_congr hV, hRaw]
  have hK := intrinsicJumpCountProfilesOfEqualCadlagPathLawsV1 P Q valid hRight hLeft hZero
    U V hmU hmV he B hB
  let D (f : NNReal → ℝ) (i : I) := Kyprianou.Ch04.pathJumpMeasure
    (fun t (_ : Unit) => f t) (fun t (_ : Unit) => Function.leftLim f t) () (B i)
  have hK' : P.map (fun w => D (U w).val) = Q.map (fun w => D (V w).val) := hK
  change P.map (D ∘ X) = Q.map (D ∘ Y)
  rw [← Measure.map_congr (hU.fun_comp D), ← Measure.map_congr (hV.fun_comp D)]
  exact hK'

