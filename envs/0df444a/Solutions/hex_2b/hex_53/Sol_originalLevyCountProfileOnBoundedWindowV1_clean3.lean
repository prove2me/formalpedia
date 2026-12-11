-- Prove2me | solution 1 for originalLevyCountProfileOnBoundedWindowV1_clean3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T19:47:51.688877+00:00
-- url     : https://prove2.me/submissions/848e1242-d808-4e4a-9cb6-f0f515264324

--
-- CLEAN RE-PUBLICATION, THIRD GENERATION (campaign round 59, route B6b).
-- Second generation card : originalLevyCountProfileOnBoundedWindowV1_clean2
-- Original card          : originalLevyCountProfileOnBoundedWindowV1_clean
-- Original proof         : submission b99ce204-3f58-4db4-908d-93f8c7292722 by WillR (see the second-generation card)
-- Same statement, same mathematics.  Two changes only:
--   (1) this card and its ancestors name the third generation, so that the
--       second-generation decomposition rows are not reproduced;
--   (2) the published preamble no longer names the ORIGINAL module of the
--       chapter-4 exercise45KLS driver.  It names the clean twin
--       (Kyprianou.Ch04.exercise45KLSCanonicalUniformDriverV1_clean), which is the
--       driver the proof actually uses.  The original carried the
--       false-as-typed children in its historical decomposition rows.
-- Attribution: the proof above is the work of WillR.
--

import Theorems.hex_cf.hex_43.Thm_canonicalGaussianAugmentedPhysicalCountsOnBoundedWindowV1_clean2
import Theorems.hex_04.hex_0f.Thm_traceSubtypeLawEqOfAmbientMapLawEqV1
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_b6.hex_e9.Thm_adaptedGenuineLeftLimitStronglyPredictableV1
import Theorems.hex_2e.hex_ed.Thm_MeasureTheory_Filtration_predictable_le_prod
import Theorems.hex_39.hex_08.Thm_nullMeasurableSectionEncardThresholdV1
import Theorems.hex_8d.hex_59.Thm_Kyprianou_Ch04_pathJumpMeasureCountV1
import Theorems.hex_e9.hex_1e.Thm_Kyprianou_Ch02_aemeasurableWholePathOfIsLevyProcessV1
import Theorems.hex_59.hex_e0.Thm_Kyprianou_Ch06_Bridges_realSourceWholePathLawEq
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Theorems.hex_c0.hex_be.Thm_Kyprianou_Ch04_exercise45KLSCanonicalUniformDriverV1_clean
import Theorems.hex_43.hex_6a.Thm_Kyprianou_Ch04_exercise45KLSCanonicalPhysicalWindowEqV1
import Theorems.hex_47.hex_6c.Thm_tendsto_leftLimWithin_of_tendsto
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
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

private theorem intrinsicJumpCountProfilesTransferOfEqualRawPathLawV1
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

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

private theorem publishedLevyProcessMeasurableRealSourceVersionV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P) :
    ∃ Y : NNReal → Ω → ℝ, Kyprianou.Ch06.IsRealLevyProcess P Y ∧
      (∀ᵐ w ∂P, ∀ t, Y t w = X t w) := by
  let W (w : Ω) := fun t : NNReal => X t w
  have hW : AEMeasurable W P := Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 P X hX
  let Y (t : NNReal) (w : Ω) := (hW.mk W w) t
  have he : ∀ᵐ w ∂P, ∀ t, Y t w = X t w := by
    filter_upwards [hW.ae_eq_mk] with w hw
    intro t
    exact congrFun hw.symm t
  have hY (t : NNReal) : Measurable (Y t) := (measurable_pi_apply t).comp hW.measurable_mk
  refine ⟨Y, ⟨hY, ?_, ?_, ?_, ?_⟩, he⟩
  · filter_upwards [he] with w hw
    rw [hw, hX.start_zero]
  · intro s t
    have hStation := (hX.stationary_increments s t).map_eq
    have hZ (w : Ω) : X t w - X 0 w = X t w := by rw [hX.start_zero]; simp
    change P.map (fun w => X (s+t) w - X s w) =
      P.map (fun w => X t w - X 0 w) at hStation
    simp_rw [hZ] at hStation
    exact (Measure.map_congr (he.mono (fun w hw => by simp only [hw]))).trans
      (hStation.trans (Measure.map_congr (he.mono (fun w hw => (hw t).symm))))
  · intro n t hMono A hA
    let U (i : Fin n) := {w : Ω | X (t i.succ) w - X (t i.castSucc) w ∈ A i}
    let V (i : Fin n) := {w : Ω | Y (t i.succ) w - Y (t i.castSucc) w ∈ A i}
    have hInd := (hX.indep_increments n t hMono.monotone).measure_inter_preimage_eq_mul
      Finset.univ (fun i _ => hA i)
    have hLeft : P {w : Ω | ∀ i, X (t i.succ) w - X (t i.castSucc) w ∈ A i} =
        ∏ i, P (U i) := by
      have heq : {w : Ω | ∀ i, X (t i.succ) w - X (t i.castSucc) w ∈ A i} =
          ⋂ i ∈ Finset.univ, U i := by ext w; simp [U]
      rw [heq]
      exact hInd
    have hUV (i : Fin n) : P (U i) = P (V i) := by
      apply measure_congr
      filter_upwards [he] with w hw
      change (X (t i.succ) w - X (t i.castSucc) w ∈ A i) = (Y (t i.succ) w - Y (t i.castSucc) w ∈ A i)
      rw [hw,hw]
    have hUVall : P {w : Ω | ∀ i, Y (t i.succ) w - Y (t i.castSucc) w ∈ A i} =
        P {w : Ω | ∀ i, X (t i.succ) w - X (t i.castSucc) w ∈ A i} := by
      apply measure_congr
      filter_upwards [he] with w hw
      change (∀ i, Y (t i.succ) w - Y (t i.castSucc) w ∈ A i) =
        (∀ i, X (t i.succ) w - X (t i.castSucc) w ∈ A i)
      simp only [hw]
    change _ = ∏ i, P (V i)
    rw [hUVall,hLeft]
    exact Finset.prod_congr rfl (fun i _ => hUV i)
  · filter_upwards [he, hX.cadlag_ae] with w hw hcad
    have heq : (fun u => Y u w) = fun u => X u w := funext hw
    rw [heq]
    intro t
    exact ⟨(hcad t).1,Or.inr (hcad t).2⟩

open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false

private theorem sourceTripletCharFunOfMarginalV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    (b : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hν : IsLevyMeasure nu)
    (ht : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (t : NNReal) (q : ℝ) :
    charFun (P.map (X t)) q =
      Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent ⟨b,sigma2,nu,hν⟩ q) := by
  rw [charFun_apply_real, integral_map (hX t).aemeasurable (by fun_prop)]
  have h1 : (fun w => Complex.exp ((q : ℂ) * (X t w : ℂ) * Complex.I)) =
      (fun w => Complex.exp (Complex.I * ((q * X t w : ℝ) : ℂ))) := by
    funext w
    push_cast
    congr 1
    ring
  rw [h1, ht.2.2.2 t q]
  have hIntegrand (x : ℝ) : (Complex.exp (Complex.I * ((q * x : ℝ) : ℂ)) - 1 -
      if |x| < 1 then Complex.I * ((q * x : ℝ) : ℂ) else 0) = levyCompensatedIntegrand q x := by
    unfold levyCompensatedIntegrand
    have h : Complex.I * ((q * x : ℝ) : ℂ) = (x : ℂ) * (q : ℂ) * Complex.I := by push_cast; ring
    rw [h]
    split_ifs <;> simp
  simp only [Kyprianou.Ch01.levyTripleExponent,hIntegrand]

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem originalRealLevyCountProfileOfCanonicalWindowV1
    {Ω I : Type} [MeasurableSpace Ω] [Countable I]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ)
    (b : ℝ) (sigma2 : NNReal) (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTrip : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 ν)
    (T : NNReal)
    (hCanonical :
      ∃ (Ω' : Type) (m : MeasurableSpace Ω'), letI : MeasurableSpace Ω' := m
        ∃ (Q : Measure Ω') (hq : IsProbabilityMeasure Q), letI : IsProbabilityMeasure Q := hq
          ∃ (N : PoissonRandomMeasure.{0,0,0} Q ν) (Z : NNReal → Ω' → ℝ),
            IsLevyProcess Z Q ∧
            (∀ t : NNReal, ∀ ξ : ℝ, charFun (Q.map (Z t)) ξ =
              Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent ⟨b,sigma2,ν,hν⟩ ξ)) ∧
            ∀ᵐ w ∂Q, ∀ B : Set ℝ, MeasurableSet B →
              (∃ a : ℝ, 0 < a ∧ B ⊆ {x : ℝ | a < |x|}) →
              ∀ C : Set (ℝ × ℝ), MeasurableSet C →
                C ⊆ Ioc (0 : ℝ) (T : ℝ) ×ˢ B →
                pathJumpMeasure Z (fun t v => Function.leftLim (fun u => Z u v) t) w C = N.N w C) :
    ∃ (Ω' : Type) (m : MeasurableSpace Ω'), letI : MeasurableSpace Ω' := m
      ∃ (Q : Measure Ω') (hq : IsProbabilityMeasure Q), letI : IsProbabilityMeasure Q := hq
        ∃ N : PoissonRandomMeasure.{0,0,0} Q ν,
          ∀ (S : Set ℝ), MeasurableSet S →
            (∃ a : ℝ, 0 < a ∧ S ⊆ {z : ℝ | a < |z|}) →
            ∀ B : I → Set (ℝ × ℝ), (∀ i, MeasurableSet (B i)) →
              (∀ i, B i ⊆ Ioc (0 : ℝ) (T : ℝ) ×ˢ S) →
              P.map (fun w i => pathJumpMeasure X
                  (fun t v => Function.leftLim (fun s => X s v) t) w (B i)) =
                Q.map (fun w i => N.N w (B i)) := by
  obtain ⟨Ω',m,Q,hq,N,Z,hZ,hZlaw,hCounts⟩ := hCanonical
  letI : MeasurableSpace Ω' := m
  letI : IsProbabilityMeasure Q := hq
  obtain ⟨Y,hY,hYZ⟩ := publishedLevyProcessMeasurableRealSourceVersionV1 Q Z hZ
  have hm (t : NNReal) : P.map (X t) = Q.map (Y t) := by
    have hmY : Q.map (Y t) = Q.map (Z t) :=
      Measure.map_congr (hYZ.mono fun _ h => h t)
    rw [hmY]
    letI : IsFiniteMeasure (P.map (X t)) := Measure.isFiniteMeasure_map P (X t)
    letI : IsFiniteMeasure (Q.map (Z t)) := Measure.isFiniteMeasure_map Q (Z t)
    apply Measure.ext_of_charFun
    funext q
    rw [sourceTripletCharFunOfMarginalV1 P X hX.1 b sigma2 ν hν hTrip t q, hZlaw t q]
  have hLaw := Kyprianou.Ch06.Bridges.realSourceWholePathLawEq P Q X Y hX hY hm
  let V (f : NNReal → ℝ) := (∀ t, ContinuousWithinAt f (Ici t) t) ∧
    ∀ t, 0 < t → Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t))
  have vzero : V (fun _ => 0) := by
    refine ⟨fun _ => continuousWithinAt_const,fun t ht => ?_⟩
    have hl := tendsto_leftLimWithin_of_tendsto (s := (univ : Set NNReal))
      (f := fun _ : NNReal => (0 : ℝ)) (a := t) ⟨0,tendsto_const_nhds⟩
    have hu : Iio t ∩ (univ : Set NNReal) = Iio t := inter_univ _
    unfold Function.leftLimWithin at hl
    rw [hu] at hl
    exact hl
  have hvalid {Λ : Type} [MeasurableSpace Λ] (R : Measure Λ) (W : NNReal → Λ → ℝ)
      (hW : Kyprianou.Ch06.IsRealLevyProcess R W) : ∀ᵐ w ∂ R, V (fun t => W t w) := by
    filter_upwards [hW.2.2.2.2] with w hw
    refine ⟨fun t => (hw t).1,fun t ht => ?_⟩
    have hh := (hw t).2.resolve_left (ne_of_gt ht)
    have hl := tendsto_leftLimWithin_of_tendsto (s := (univ : Set NNReal))
      (f := fun u => W u w) (a := t) (by simpa using hh)
    have hu : Iio t ∩ (univ : Set NNReal) = Iio t := inter_univ _
    unfold Function.leftLimWithin at hl
    rw [hu] at hl
    exact hl
  have hL0 (f : NNReal → ℝ) (_h : V f) : Function.leftLim f 0 = f 0 := by
    rw [Function.leftLim, if_pos]
    left
    simp
  refine ⟨Ω',m,Q,hq,N,?_⟩
  intro S hS hSep C hC hSub
  have hp := intrinsicJumpCountProfilesTransferOfEqualRawPathLawV1 P Q
    V ⟨_,vzero⟩ (fun _ h => h.1) (fun _ h => h.2) hL0
    (fun w t => X t w) (fun w t => Y t w) (measurable_pi_lambda _ hX.1)
    (measurable_pi_lambda _ hY.1) (hvalid P X hX) (hvalid Q Y hY) hLaw C hC
  refine hp.trans (Measure.map_congr ?_)
  filter_upwards [hYZ,hCounts] with w hw hCw
  funext i
  have hZL : (fun t => Y t w) = fun t => Z t w := funext hw
  have hyz : pathJumpMeasure Y (fun t v => Function.leftLim (fun s => Y s v) t) w (C i) =
      pathJumpMeasure Z (fun t v => Function.leftLim (fun s => Z s v) t) w (C i) := by
    change pathJumpMeasure (fun t (_ : Unit) => Y t w)
      (fun t (_ : Unit) => Function.leftLim (fun s => Y s w) t) () (C i) =
        pathJumpMeasure (fun t (_ : Unit) => Z t w)
        (fun t (_ : Unit) => Function.leftLim (fun s => Z s w) t) () (C i)
    have hzF : (fun t (_ : Unit) => Y t w) = (fun t (_ : Unit) => Z t w) := by
      funext t u
      exact hw t
    rw [hzF,hZL]
  exact hyz.trans (hCw S hS hSep (C i) (hC i) (hSub i))

theorem solution
    {Ω I : Type} [MeasurableSpace Ω] [Countable I]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ)
    (b : ℝ) (sigma2 : NNReal) (ν : Measure ℝ) [SigmaFinite ν]
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTrip : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 ν)
    (T : NNReal) :
    ∃ (Ω' : Type) (m : MeasurableSpace Ω'), letI : MeasurableSpace Ω' := m
      ∃ (Q : Measure Ω') (hq : IsProbabilityMeasure Q), letI : IsProbabilityMeasure Q := hq
        ∃ N : PoissonRandomMeasure.{0,0,0} Q ν,
          ∀ (S : Set ℝ), MeasurableSet S →
            (∃ a : ℝ, 0 < a ∧ S ⊆ {z : ℝ | a < |z|}) →
            ∀ B : I → Set (ℝ × ℝ), (∀ i, MeasurableSet (B i)) →
              (∀ i, B i ⊆ Ioc (0 : ℝ) (T : ℝ) ×ˢ S) →
              P.map (fun w i => pathJumpMeasure X
                  (fun t v => Function.leftLim (fun s => X s v) t) w (B i)) =
                Q.map (fun w i => N.N w (B i)) := by
  have hν : IsLevyMeasure ν := ⟨hTrip.1,hTrip.2.1⟩
  let σ := NNReal.sqrt sigma2
  have hsq : σ ^ 2 = sigma2 := NNReal.sq_sqrt sigma2
  obtain ⟨Ω',m,Q,hQ,N,Z,hZ,hLaw,hCount⟩ :=
    canonicalGaussianAugmentedPhysicalCountsOnBoundedWindowV1_clean2 b σ ν hν T
  letI : MeasurableSpace Ω' := m
  letI : IsProbabilityMeasure Q := hQ
  apply originalRealLevyCountProfileOfCanonicalWindowV1 P X b sigma2 ν hν hX hTrip T
  exact ⟨Ω',m,Q,hQ,N,Z,hZ,fun t q => by simpa only [hsq] using hLaw t q,hCount⟩

