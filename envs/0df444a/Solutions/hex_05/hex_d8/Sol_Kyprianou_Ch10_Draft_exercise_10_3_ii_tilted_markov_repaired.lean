-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_3_ii_tilted_markov_repaired
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T03:46:41.375614+00:00
-- url     : https://prove2.me/submissions/215591de-885f-4b13-a39f-3f56d72f935b

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_2b.hex_e8.Def_Kyprianou_Ch10_TiltedTransitionKernel
import Theorems.hex_0f.hex_e7.Thm_Kyprianou_Ch10_Grey_actual_scaled_branching_martingale
import Theorems.hex_4b.hex_2c.Thm_Kyprianou_Ch10_Grey_finite_horizon_size_biased_laws_compatible
import Theorems.hex_7d.hex_87.Thm_Kyprianou_Ch10_Grey_population_markov_restricted_law
import Theorems.hex_53.hex_fd.Thm_Kyprianou_Ch10_Grey_actual_population_transition_kernel
import Theorems.hex_26.hex_c7.Thm_Kyprianou_Ch10_Grey_zero_initial_population_has_zero_coordinates

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hCad : HasCadlagPaths Y)
    (hCons : ConservativePopulation Y) (hT : HasIdentifiedMechanism Y T)
    (hSlope : HasRightSlope (Mechanism.psi T) (rho : EReal)) (hrho : 0 ≤ rho)
    (hk : T.killing = 0)
    (hDeriv : Tendsto
      (fun θ : Time =>
        deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
      atTop atTop)
    (hTail : ∃ a : Time, 0 < a ∧
      (∫⁻ s in Set.Ici (a : ℝ),
        (if 0 < Mechanism.psi T (Real.toNNReal s) then
          ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
         else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤)
    (hρ0 : rho = 0) (x : Time) (hx : 0 < x)
    (C : Conditioning.CandidateLaw Ω)
    (hCnd : Kyprianou.Ch10.StageDConditioning.IsPopulationConditioning Y rho x C) :
    ∀ (s t : Time) (A : Set Ω), MeasurableSet[naturalPast Y s] A →
      ∀ B : Set Mass, MeasurableSet B →
        C.tilted (A ∩ {ω | Y.process (s + t) ω ∈ B}) =
          ∫⁻ ω in A, Kyprianou.Ch10.tiltedTransition Y t (Y.process s ω) B ∂ C.tilted := by
  -- The branching hypothesis is shadowed by `MeasurableSet B` binders below; keep an alias.
  have hBranch : HasBranching Y := hB
  -- The original law at the starting mass is a probability measure; register it
  -- once so finiteness instances for `Y.law x` never get stuck on a metavariable.
  haveI hLawXProb : IsProbabilityMeasure (Y.law x) := Y.probability x
  -- Unpack the conditioning data.
  have hCfilt : ∀ u : Time, C.filtration u = naturalPast Y u := hCnd.2.1
  have hCdens : ∀ (u : Time) (E : Set Ω), 0 < u →
      @MeasurableSet Ω (C.filtration u) E →
      C.tilted E = ∫⁻ ω in E, populationDensity Y rho x u ω ∂ Y.law x := hCnd.2.2
  -- The path map is measurable; hence naturalPast sets are ambient-measurable.
  have hπmeas : ∀ u : Time,
      Measurable (fun ω : Ω => fun v : {v : Time // v ≤ u} => Y.process v.1 ω) :=
    fun u => measurable_pi_lambda _ (fun v => Y.measurable_coordinate v.1)
  have hAmb : ∀ {u : Time} {E : Set Ω}, MeasurableSet[naturalPast Y u] E → MeasurableSet E := by
    intro u E hE
    unfold naturalPast at hE
    obtain ⟨E', hE', hEq⟩ := MeasurableSpace.measurableSet_comap.mp hE
    rw [← hEq]
    exact (hπmeas u) hE'
  -- A coordinate event is naturalPast-measurable at any later time.
  have hCoord : ∀ {u v : Time}, v ≤ u → ∀ {B : Set Mass}, MeasurableSet B →
      MeasurableSet[naturalPast Y u] {ω | Y.process v ω ∈ B} := by
    intro u v huv B hB
    unfold naturalPast
    refine MeasurableSpace.measurableSet_comap.mpr
      ⟨{p : {w : Time // w ≤ u} → Mass | p ⟨v, huv⟩ ∈ B}, ?_, rfl⟩
    show MeasurableSet ((fun p : {w : Time // w ≤ u} → Mass => p ⟨v, huv⟩) ⁻¹' B)
    exact (measurable_pi_apply (⟨v, huv⟩ : {w : Time // w ≤ u})) hB
  -- The natural past only grows with time (via the candidate filtration).
  have hFiltMono : ∀ {u v : Time}, u ≤ v → ∀ {E : Set Ω},
      MeasurableSet[naturalPast Y u] E → MeasurableSet[naturalPast Y v] E := by
    intro u v huv E hE
    have hE' : @MeasurableSet Ω (C.filtration u) E := by rw [hCfilt]; exact hE
    have hle := C.filtration_increases huv _ hE'
    rw [hCfilt] at hle
    exact hle
  -- The population density is measurable, and at rho = 0 it is Y_u / x.
  have hDensMeas : ∀ u : Time, Measurable (populationDensity Y rho x u) := by
    intro u
    show Measurable (fun ω : Ω =>
      ENNReal.ofReal (Real.exp (rho * (u : ℝ)) * (Y.process u ω).toReal / (x : ℝ)))
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (ENNReal.measurable_toReal.comp (Y.measurable_coordinate u))).div_const _)
  have hDens0 : ∀ (u : Time) (ω : Ω),
      populationDensity Y rho x u ω = ENNReal.ofReal ((Y.process u ω).toReal / (x : ℝ)) := by
    intro u ω
    show ENNReal.ofReal (Real.exp (rho * (u : ℝ)) * (Y.process u ω).toReal / (x : ℝ)) = _
    rw [hρ0]
    simp
  -- The transition kernel is measurable and finite (hence s-finite).
  have hKernMeas : ∀ t : Time, Measurable (extendedTransition Y t) :=
    fun t => Kyprianou.Ch10.Grey.actual_population_transition_kernel Y hB t
  have hFin : ∀ t : Time, ProbabilityTheory.IsFiniteKernel
      (⟨extendedTransition Y t, hKernMeas t⟩ : ProbabilityTheory.Kernel Mass Mass) := by
    intro t
    refine ⟨1, ENNReal.one_lt_top, fun y => ?_⟩
    by_cases hy : y = ⊤
    · subst hy
      show (extendedTransition Y t (⊤ : Mass)) Set.univ ≤ 1
      rw [Kyprianou.Ch10.extendedTransition_top]
      simp
    · show (extendedTransition Y t y) Set.univ ≤ 1
      have h2 : extendedTransition Y t y = transition Y t y.toNNReal := by
        show (if y = ⊤ then Measure.dirac (⊤ : Mass) else transition Y t y.toNNReal) = _
        rw [if_neg hy]
      rw [h2]
      show ((Y.law y.toNNReal).map (Y.process t)) Set.univ ≤ 1
      haveI := Y.probability y.toNNReal
      haveI hprob : IsProbabilityMeasure ((Y.law y.toNNReal).map (Y.process t)) :=
        MeasureTheory.Measure.isProbabilityMeasure_map
          (Y.measurable_coordinate t).aemeasurable
      exact le_of_eq measure_univ
  -- The size-biased kernel is measurable in its starting mass.
  have hQTmeas : ∀ (t : Time) (B : Set Mass), MeasurableSet B →
      Measurable (fun y : Mass => Kyprianou.Ch10.tiltedTransition Y t y B) := by
    intro t B hB
    have hraw : Measurable (fun y : Mass =>
        ∫⁻ m in B, ENNReal.ofReal (m.toReal / y.toReal) ∂ extendedTransition Y t y) := by
      haveI := hFin t
      have hf : Measurable (Function.uncurry fun y m : Mass =>
          ENNReal.ofReal (m.toReal / y.toReal)) := by
        have h1 : Measurable (fun p : Mass × Mass => (p.2.toReal / p.1.toReal : ℝ)) :=
          (ENNReal.measurable_toReal.comp measurable_snd).div
            (ENNReal.measurable_toReal.comp measurable_fst)
        exact ENNReal.measurable_ofReal.comp h1
      exact Measurable.setLIntegral_kernel_prod_right (κ :=
        (⟨extendedTransition Y t, hKernMeas t⟩ : ProbabilityTheory.Kernel Mass Mass)) hf hB
    show Measurable (fun y : Mass =>
      if y = 0 then (Measure.dirac (0 : Mass)) B
      else if y = ⊤ then (Measure.dirac (⊤ : Mass)) B
      else ∫⁻ m in B, ENNReal.ofReal (m.toReal / y.toReal) ∂ extendedTransition Y t y)
    exact Measurable.ite (measurableSet_singleton (0 : Mass)) measurable_const
      (Measurable.ite (measurableSet_singleton (⊤ : Mass)) measurable_const hraw)
  -- The martingale / compatibility donors: Q u is a probability, compatible.
  obtain ⟨F, hF, hMart⟩ :=
    Kyprianou.Ch10.Grey.actual_scaled_branching_martingale Y T hB hM hT hk rho hSlope hrho x hx
  obtain ⟨hQprob, hQcons⟩ :=
    Kyprianou.Ch10.Grey.finite_horizon_size_biased_laws_compatible Y rho x hx F hMart
  -- C.tilted agrees with the withDensity law on every naturalPast-u event, u > 0.
  have hCQ : ∀ (u : Time), 0 < u → ∀ E : Set Ω, MeasurableSet[naturalPast Y u] E →
      C.tilted E = (Y.law x).withDensity (populationDensity Y rho x u) E := by
    intro u hu E hE
    have hE' : @MeasurableSet Ω (C.filtration u) E := by rw [hCfilt]; exact hE
    rw [hCdens u E hu hE']
    exact (MeasureTheory.withDensity_apply _ (hAmb hE)).symm
  -- C.tilted is a probability measure: at u = x it agrees with the withDensity law,
  -- which is a probability by the size-biased compatibility donor.
  haveI hCtProb : IsProbabilityMeasure C.tilted := ⟨by
    have h := hCQ x hx Set.univ MeasurableSet.univ
    haveI hQx : IsProbabilityMeasure ((Y.law x).withDensity (populationDensity Y rho x x)) :=
      hQprob x
    rw [h]
    exact hQx.measure_univ⟩
  -- Small lintegral helpers.
  have hsetcongr : ∀ {μ : Measure Ω} {s : Set Ω} {f g : Ω → ℝ≥0∞}, MeasurableSet s →
      (∀ᵐ ω ∂ μ, ω ∈ s → f ω = g ω) → (∫⁻ ω in s, f ω ∂ μ) = ∫⁻ ω in s, g ω ∂ μ := by
    intro μ s f g hs h
    rw [← MeasureTheory.lintegral_indicator hs f, ← MeasureTheory.lintegral_indicator hs g]
    apply MeasureTheory.lintegral_congr_ae
    filter_upwards [h] with ω hω
    by_cases hωs : ω ∈ s
    · simp [hωs, hω hωs]
    · simp [hωs]
  have hsetzero : ∀ {μ : Measure Ω} {s : Set Ω} {f : Ω → ℝ≥0∞}, MeasurableSet s →
      Measurable f → (∀ᵐ ω ∂ μ, ω ∈ s → f ω = 0) → (∫⁻ ω in s, f ω ∂ μ) = 0 := by
    intro μ s f hs hf h
    rw [← MeasureTheory.lintegral_indicator hs f,
      MeasureTheory.lintegral_eq_zero_iff (hf.indicator hs)]
    filter_upwards [h] with ω hω
    by_cases hωs : ω ∈ s
    · simp [hωs, hω hωs]
    · simp [hωs]
  have hind : ∀ {g : Mass → ℝ≥0∞} {E : Set Mass} {f : Ω → Mass},
      (E.indicator g) ∘ f = (f ⁻¹' E).indicator (g ∘ f) := by
    intro g E f
    funext ω
    by_cases h : f ω ∈ E <;> simp [h, Set.indicator_of_mem, Set.indicator_of_notMem]
  -- Pushforward of a set integral through a measurable map.
  have hmapset : ∀ {μ : Measure Ω} {φ : Ω → Mass} {B : Set Mass} {f : Mass → ℝ≥0∞},
      Measurable φ → MeasurableSet B → Measurable f →
      (∫⁻ m in B, f m ∂ μ.map φ) =
        ∫⁻ ω in {ω | φ ω ∈ B}, f (φ ω) ∂ μ := by
    intro μ φ B f hφ hB hf
    have e1 : (∫⁻ m in B, f m ∂ μ.map φ) =
        ∫⁻ ω, (B.indicator f) (φ ω) ∂ μ := by
      rw [← MeasureTheory.lintegral_indicator hB]
      exact MeasureTheory.lintegral_map (hf.indicator hB) hφ
    have e2 : (∫⁻ ω, (B.indicator f) (φ ω) ∂ μ) =
        ∫⁻ ω in {ω | φ ω ∈ B}, f (φ ω) ∂ μ := by
      have key : (∫⁻ ω in {ω | φ ω ∈ B}, f (φ ω) ∂ μ) =
          ∫⁻ ω, (φ ⁻¹' B).indicator (f ∘ φ) ω ∂ μ := by
        show (∫⁻ ω in φ ⁻¹' B, (f ∘ φ) ω ∂ μ) = _
        exact (MeasureTheory.lintegral_indicator (hφ hB) (f ∘ φ)).symm
      rw [key]
      apply MeasureTheory.lintegral_congr_ae
      filter_upwards with ω
      by_cases h : φ ω ∈ B <;> simp [h]
    exact e1.trans e2
  -- Pointwise kernel identity: QT(y,B) * (y/x) = E_{extTrans t y}[1_B * (./x)].
  have hPt : ∀ (t : Time) (B : Set Mass), MeasurableSet B → ∀ y : Mass,
      Kyprianou.Ch10.tiltedTransition Y t y B * ENNReal.ofReal (y.toReal / (x : ℝ)) =
        ∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂ extendedTransition Y t y := by
    intro t B hB y
    have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
    by_cases h0 : y = 0
    · subst h0
      have hLHS : Kyprianou.Ch10.tiltedTransition Y t (0 : Mass) B *
          ENNReal.ofReal ((0 : Mass).toReal / (x : ℝ)) = 0 := by
        simp [Kyprianou.Ch10.tiltedTransition]
      have hRHS : (∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
          extendedTransition Y t (0 : Mass)) = 0 := by
        have hEt : extendedTransition Y t (0 : Mass) = (Y.law 0).map (Y.process t) := by
          show (if (0 : Mass) = ⊤ then Measure.dirac (⊤ : Mass)
            else transition Y t (0 : Mass).toNNReal) = (Y.law 0).map (Y.process t)
          rw [if_neg (by simp), ENNReal.toNNReal_zero]
          rfl
        rw [hEt]
        have hf0 : Measurable (fun m : Mass => ENNReal.ofReal (m.toReal / (x : ℝ))) :=
          ENNReal.measurable_ofReal.comp (ENNReal.measurable_toReal.div_const _)
        rw [hmapset (Y.measurable_coordinate t) hB hf0]
        apply hsetzero ((Y.measurable_coordinate t) hB)
        · have hfm : Measurable (fun ω : Ω =>
              ENNReal.ofReal ((Y.process t ω).toReal / (x : ℝ))) :=
            ENNReal.measurable_ofReal.comp
              ((ENNReal.measurable_toReal.div_const (x : ℝ)).comp
                (Y.measurable_coordinate t))
          exact hfm
        · have hz : ∀ᵐ ω ∂ Y.law 0, Y.process t ω = 0 :=
            Kyprianou.Ch10.Grey.zero_initial_population_has_zero_coordinates Y T hT t
          filter_upwards [hz] with ω hω hωmem
          rw [hω]
          simp
      rw [hLHS, hRHS]
    · by_cases hT : y = ⊤
      · subst hT
        have hLHS : Kyprianou.Ch10.tiltedTransition Y t (⊤ : Mass) B *
            ENNReal.ofReal ((⊤ : Mass).toReal / (x : ℝ)) = 0 := by
          simp [Kyprianou.Ch10.tiltedTransition]
        have hRHS : (∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
            extendedTransition Y t (⊤ : Mass)) = 0 := by
          rw [Kyprianou.Ch10.extendedTransition_top]
          rw [← MeasureTheory.lintegral_indicator hB]
          rw [MeasureTheory.lintegral_dirac]
          by_cases hmem : (⊤ : Mass) ∈ B
          · simp [hmem]
          · simp [hmem]
        rw [hLHS, hRHS]
      · have hyR : y.toReal ≠ 0 := by
          rw [ne_eq, ENNReal.toReal_eq_zero_iff]
          push_neg
          exact ⟨h0, hT⟩
        have hmul : ∀ m : Mass, ENNReal.ofReal (m.toReal / y.toReal) *
            ENNReal.ofReal (y.toReal / (x : ℝ)) = ENNReal.ofReal (m.toReal / (x : ℝ)) := by
          intro m
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ m.toReal / y.toReal)]
          congr 1
          rw [div_mul_div_comm, mul_comm m.toReal y.toReal, mul_div_mul_left _ _ hyR]
        have hfm : Measurable (fun m : Mass => ENNReal.ofReal (m.toReal / y.toReal)) :=
          ENNReal.measurable_ofReal.comp (ENNReal.measurable_toReal.div_const _)
        have hQT : Kyprianou.Ch10.tiltedTransition Y t y B =
            ∫⁻ m in B, ENNReal.ofReal (m.toReal / y.toReal) ∂ extendedTransition Y t y := by
          show (if y = 0 then (Measure.dirac (0 : Mass)) B
            else if y = ⊤ then (Measure.dirac (⊤ : Mass)) B
            else ∫⁻ m in B, ENNReal.ofReal (m.toReal / y.toReal) ∂ extendedTransition Y t y) = _
          rw [if_neg h0, if_neg hT]
        rw [hQT]
        rw [← MeasureTheory.lintegral_indicator hB
          (fun m => ENNReal.ofReal (m.toReal / y.toReal)),
          ← MeasureTheory.lintegral_indicator hB
          (fun m => ENNReal.ofReal (m.toReal / (x : ℝ)))]
        rw [← MeasureTheory.lintegral_mul_const _ (hfm.indicator hB)]
        apply MeasureTheory.lintegral_congr_ae
        filter_upwards with m
        by_cases hmB : m ∈ B
        · simp [hmB, hmul m]
        · simp [hmB]
  -- R1: on naturalPast-u events, C.tilted-integrals of factored functions
  -- agree with the withDensity law. (u > 0.)
  have hR1 : ∀ (u : Time), 0 < u →
      ∀ (g : ({v : Time // v ≤ u} → Mass) → ℝ≥0∞), Measurable g →
      ∀ E : Set Ω, MeasurableSet[naturalPast Y u] E →
      (∫⁻ ω in E, g (fun v => Y.process v.1 ω) ∂ C.tilted) =
        ∫⁻ ω in E, g (fun v => Y.process v.1 ω) ∂
          (Y.law x).withDensity (populationDensity Y rho x u) := by
    intro u hu g hg E hE
    obtain ⟨E', hE', hEq⟩ := by
      have htmp := hE
      unfold naturalPast at htmp
      exact MeasurableSpace.measurableSet_comap.mp htmp
    have hmap : (C.tilted).map (fun ω : Ω => fun v : {v : Time // v ≤ u} => Y.process v.1 ω) =
        ((Y.law x).withDensity (populationDensity Y rho x u)).map
          (fun ω : Ω => fun v : {v : Time // v ≤ u} => Y.process v.1 ω) := by
      apply MeasureTheory.Measure.ext
      intro S hS
      rw [MeasureTheory.Measure.map_apply (hπmeas u) hS,
        MeasureTheory.Measure.map_apply (hπmeas u) hS]
      apply hCQ u hu
      unfold naturalPast
      exact MeasurableSpace.measurableSet_comap.mpr ⟨S, hS, rfl⟩
    have hstep : ∀ μ : Measure Ω,
        (∫⁻ ω in E, g (fun v => Y.process v.1 ω) ∂ μ) =
          ∫⁻ p in E', g p ∂ (μ.map (fun ω : Ω => fun v : {v : Time // v ≤ u} => Y.process v.1 ω)) := by
      intro μ
      have e1 : (∫⁻ ω in E, g (fun v => Y.process v.1 ω) ∂ μ) =
          ∫⁻ ω, E.indicator (g ∘ (fun ω : Ω => fun v : {v : Time // v ≤ u} => Y.process v.1 ω)) ω ∂ μ :=
        (MeasureTheory.lintegral_indicator (hAmb hE) _).symm
      have e2 : E.indicator (g ∘ (fun ω : Ω => fun v : {v : Time // v ≤ u} => Y.process v.1 ω)) =
          (E'.indicator g) ∘ (fun ω : Ω => fun v : {v : Time // v ≤ u} => Y.process v.1 ω) := by
        have hmem : ∀ ω : Ω,
            (fun v : {v : Time // v ≤ u} => Y.process v.1 ω) ∈ E' ↔ ω ∈ E := by
          intro ω
          constructor
          · intro h
            rw [← hEq]
            exact h
          · intro h
            rw [← hEq] at h
            exact h
        funext ω
        by_cases h : (fun v : {v : Time // v ≤ u} => Y.process v.1 ω) ∈ E'
        · have hω : ω ∈ E := (hmem ω).mp h
          simp [Set.indicator_of_mem hω, Set.indicator_of_mem h]
        · have hω : ω ∉ E := fun hh => h ((hmem ω).mpr hh)
          simp [Set.indicator_of_notMem hω, Set.indicator_of_notMem h]
      have e3 : (∫⁻ ω, (E'.indicator g) ((fun ω : Ω => fun v : {v : Time // v ≤ u} => Y.process v.1 ω) ω) ∂ μ) =
          ∫⁻ p in E', g p ∂ (μ.map (fun ω : Ω => fun v : {v : Time // v ≤ u} => Y.process v.1 ω)) := by
        rw [← MeasureTheory.lintegral_map (Measurable.indicator hg hE') (hπmeas u),
          MeasureTheory.lintegral_indicator hE' g]
      rw [e1, e2]
      exact e3
    rw [hstep, hstep, hmap]
  -- LHS = middle quantity, whenever 0 < s + t.
  have hLHS : ∀ (s t : Time) (A : Set Ω), MeasurableSet[naturalPast Y s] A →
      ∀ B : Set Mass, MeasurableSet B → 0 < s + t →
      C.tilted (A ∩ {ω | Y.process (s + t) ω ∈ B}) =
        ∫⁻ ω in A, ∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
          extendedTransition Y t (Y.process s ω) ∂ Y.law x := by
    intro s t A hA B hB hst
    have hE : MeasurableSet[naturalPast Y (s + t)] (A ∩ {ω | Y.process (s + t) ω ∈ B}) :=
      (hFiltMono (le_add_of_nonneg_right (by positivity : (0 : Time) ≤ t)) hA).inter (hCoord le_rfl hB)
    have hf : Measurable (fun m : Mass => ENNReal.ofReal (m.toReal / (x : ℝ))) :=
      ENNReal.measurable_ofReal.comp (ENNReal.measurable_toReal.div_const _)
    have step1 : (∫⁻ ω in A ∩ {ω | Y.process (s + t) ω ∈ B},
          ENNReal.ofReal ((Y.process (s + t) ω).toReal / (x : ℝ)) ∂ Y.law x) =
        ∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
          (((Y.law x).restrict A).map (Y.process (s + t))) := by
      have e1 : (∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
            (((Y.law x).restrict A).map (Y.process (s + t)))) =
          ∫⁻ ω, (B.indicator (fun m : Mass => ENNReal.ofReal (m.toReal / (x : ℝ))))
            (Y.process (s + t) ω) ∂ ((Y.law x).restrict A) := by
        rw [← MeasureTheory.lintegral_indicator hB]
        exact MeasureTheory.lintegral_map (hf.indicator hB) (Y.measurable_coordinate (s + t))
      have e2 : (∫⁻ ω, (B.indicator (fun m : Mass => ENNReal.ofReal (m.toReal / (x : ℝ))))
            (Y.process (s + t) ω) ∂ ((Y.law x).restrict A)) =
          ∫⁻ ω in A, (B.indicator (fun m : Mass => ENNReal.ofReal (m.toReal / (x : ℝ))))
            (Y.process (s + t) ω) ∂ Y.law x := rfl
      have e3 : (∫⁻ ω in A, (B.indicator (fun m : Mass => ENNReal.ofReal (m.toReal / (x : ℝ))))
            (Y.process (s + t) ω) ∂ Y.law x) =
          ∫⁻ ω in A ∩ {ω | Y.process (s + t) ω ∈ B},
            ENNReal.ofReal ((Y.process (s + t) ω).toReal / (x : ℝ)) ∂ Y.law x := by
        have e3a : (∫⁻ ω in A, (B.indicator (fun m : Mass => ENNReal.ofReal (m.toReal / (x : ℝ))))
              (Y.process (s + t) ω) ∂ Y.law x) =
            ∫⁻ ω, A.indicator (fun ω => (B.indicator (fun m : Mass =>
              ENNReal.ofReal (m.toReal / (x : ℝ)))) (Y.process (s + t) ω)) ω ∂ Y.law x :=
          (MeasureTheory.lintegral_indicator (hAmb hA) _).symm
        have e3b : (∫⁻ ω in A ∩ {ω | Y.process (s + t) ω ∈ B},
              ENNReal.ofReal ((Y.process (s + t) ω).toReal / (x : ℝ)) ∂ Y.law x) =
            ∫⁻ ω, (A ∩ {ω | Y.process (s + t) ω ∈ B}).indicator
              (fun ω => ENNReal.ofReal ((Y.process (s + t) ω).toReal / (x : ℝ))) ω ∂ Y.law x :=
          (MeasureTheory.lintegral_indicator (hAmb hE) _).symm
        rw [e3a, e3b]
        apply MeasureTheory.lintegral_congr_ae
        filter_upwards with ω
        by_cases hAω : ω ∈ A <;> by_cases h : Y.process (s + t) ω ∈ B <;> simp [hAω, h]
      rw [e1, e2, e3]
    have step2 : (∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
          (((Y.law x).restrict A).map (Y.process (s + t)))) =
        ∫⁻ ω in A, ∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
          extendedTransition Y t (Y.process s ω) ∂ Y.law x := by
      have hH : Measurable (fun y : Mass =>
          ∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂ extendedTransition Y t y) := by
        haveI := hFin t
        have hf2 : Measurable (Function.uncurry fun _ m : Mass =>
            ENNReal.ofReal (m.toReal / (x : ℝ))) :=
          ENNReal.measurable_ofReal.comp
            ((ENNReal.measurable_toReal.comp measurable_snd).div_const _)
        exact Measurable.setLIntegral_kernel_prod_right (κ :=
          (⟨extendedTransition Y t, hKernMeas t⟩ : ProbabilityTheory.Kernel Mass Mass)) hf2 hB
      have e1 : (∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
            (((Y.law x).restrict A).map (Y.process (s + t)))) =
          ∫⁻ y, ∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
            extendedTransition Y t y ∂ (((Y.law x).restrict A).map (Y.process s)) := by
        rw [Kyprianou.Ch10.Grey.population_markov_restricted_law Y hBranch hM x s t A hA]
        rw [← MeasureTheory.lintegral_indicator hB
          (fun m => ENNReal.ofReal (m.toReal / (x : ℝ)))]
        rw [MeasureTheory.Measure.lintegral_bind (hKernMeas t).aemeasurable
          ((hf.indicator hB).aemeasurable)]
        simp only [MeasureTheory.lintegral_indicator hB]
      have e2 : (∫⁻ y, ∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
            extendedTransition Y t y ∂ (((Y.law x).restrict A).map (Y.process s))) =
          ∫⁻ ω, (fun y : Mass => ∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
            extendedTransition Y t y) (Y.process s ω) ∂ ((Y.law x).restrict A) :=
        MeasureTheory.lintegral_map hH (Y.measurable_coordinate s)
      rw [e1, e2]
    calc C.tilted (A ∩ {ω | Y.process (s + t) ω ∈ B})
        = ∫⁻ ω in A ∩ {ω | Y.process (s + t) ω ∈ B},
            populationDensity Y rho x (s + t) ω ∂ Y.law x :=
          hCdens _ _ hst (by rw [hCfilt]; exact hE)
      _ = ∫⁻ ω in A ∩ {ω | Y.process (s + t) ω ∈ B},
            ENNReal.ofReal ((Y.process (s + t) ω).toReal / (x : ℝ)) ∂ Y.law x :=
          hsetcongr (hAmb hE) (Filter.Eventually.of_forall (fun ω _ => hDens0 _ ω))
      _ = _ := step1
      _ = _ := step2
  intro s t A hA B hB
  classical
  -- Case split on s = 0 vs 0 < s, and t = 0 vs 0 < t.
  rcases eq_or_lt_of_le (by positivity : (0 : Time) ≤ s) with hs0 | hspos
  · -- s = 0.
    subst hs0
    simp only [zero_add] at *
    rcases eq_or_lt_of_le (by positivity : (0 : Time) ≤ t) with ht0 | htpos
    · -- s = t = 0: QT 0 y B = [y ∈ B] for every y.
      subst ht0
      have hQT0 : ∀ y : Mass, Kyprianou.Ch10.tiltedTransition Y 0 y B =
          if y ∈ B then 1 else 0 := by
        intro y
        by_cases h0 : y = 0
        · subst h0
          have hTT : Kyprianou.Ch10.tiltedTransition Y 0 (0 : Mass) B =
              (Measure.dirac (0 : Mass)) B := by
            simp [Kyprianou.Ch10.tiltedTransition]
          rw [hTT, MeasureTheory.Measure.dirac_apply' _ hB]
          by_cases hmem : (0 : Mass) ∈ B <;> simp [hmem]
        · by_cases hT : y = ⊤
          · subst hT
            show (Measure.dirac (⊤ : Mass)) B = _
            rw [MeasureTheory.Measure.dirac_apply' _ hB]
            by_cases hmem : (⊤ : Mass) ∈ B <;> simp [hmem]
          · have hyR : y.toReal ≠ 0 := by
              rw [ne_eq, ENNReal.toReal_eq_zero_iff]
              push_neg
              exact ⟨h0, hT⟩
            have hEt : extendedTransition Y 0 y = transition Y 0 y.toNNReal := by
              show (if y = ⊤ then Measure.dirac (⊤ : Mass) else transition Y 0 y.toNNReal) = _
              rw [if_neg hT]
            have hz : ∀ᵐ ω ∂ Y.law y.toNNReal, Y.process 0 ω = (y.toNNReal : Mass) := by
              rw [MeasureTheory.ae_iff]
              have hmeas : MeasurableSet {ω | Y.process 0 ω = (y.toNNReal : Mass)} :=
                (Y.measurable_coordinate 0) (measurableSet_singleton _)
              have h1 : (Y.law y.toNNReal) {ω | Y.process 0 ω = (y.toNNReal : Mass)} = 1 :=
                Y.starts_at y.toNNReal
              haveI := Y.probability y.toNNReal
              have h2 := MeasureTheory.measure_compl hmeas (measure_ne_top (Y.law y.toNNReal) _)
              rw [h1, measure_univ] at h2
              rw [Set.compl_ofPred] at h2
              simpa using h2
            have hInt : (∫⁻ m in B, ENNReal.ofReal (m.toReal / y.toReal) ∂
                extendedTransition Y 0 y) = (Y.law y.toNNReal) {ω | Y.process 0 ω ∈ B} := by
              rw [hEt]
              show (∫⁻ m in B, ENNReal.ofReal (m.toReal / y.toReal) ∂
                  (Y.law y.toNNReal).map (Y.process 0)) = _
              have hfI : Measurable (fun m : Mass => ENNReal.ofReal (m.toReal / y.toReal)) :=
                ENNReal.measurable_ofReal.comp (ENNReal.measurable_toReal.div_const _)
              rw [hmapset (Y.measurable_coordinate 0) hB hfI]
              have hconv : (∫⁻ ω in {ω | Y.process 0 ω ∈ B},
                    ENNReal.ofReal ((Y.process 0 ω).toReal / y.toReal) ∂ Y.law y.toNNReal) =
                  ∫⁻ ω in {ω | Y.process 0 ω ∈ B}, 1 ∂ Y.law y.toNNReal := by
                apply hsetcongr ((Y.measurable_coordinate 0) hB)
                filter_upwards [hz] with ω hω _
                rw [hω, ENNReal.coe_toNNReal hT, div_self hyR]
                simp
              rw [hconv, MeasureTheory.setLIntegral_const]
              simp
            have hmeas : (Y.law y.toNNReal) {ω | Y.process 0 ω ∈ B} =
                if y ∈ B then 1 else 0 := by
              by_cases hmem : y ∈ B
              · have hsub : {ω | Y.process 0 ω = (y.toNNReal : Mass)} ⊆
                    {ω | Y.process 0 ω ∈ B} := by
                  intro ω hω
                  show Y.process 0 ω ∈ B
                  rw [hω, ENNReal.coe_toNNReal hT]
                  exact hmem
                have hnull : (Y.law y.toNNReal) {ω | Y.process 0 ω ∈ B}ᶜ = 0 := by
                  apply measure_mono_null
                    (t := {ω | Y.process 0 ω = (y.toNNReal : Mass)}ᶜ)
                  · intro ω hω
                    show Y.process 0 ω ≠ (y.toNNReal : Mass)
                    intro hcon
                    exact hω (hsub hcon)
                  · have hcompl : (Y.law y.toNNReal)
                        {ω | Y.process 0 ω = (y.toNNReal : Mass)}ᶜ = 0 := by
                      have hmeas2 : MeasurableSet {ω | Y.process 0 ω = (y.toNNReal : Mass)} :=
                        (Y.measurable_coordinate 0) (measurableSet_singleton _)
                      have h1 : (Y.law y.toNNReal) {ω | Y.process 0 ω = (y.toNNReal : Mass)} = 1 :=
                        Y.starts_at y.toNNReal
                      haveI := Y.probability y.toNNReal
                      have h2 := MeasureTheory.measure_compl hmeas2 (measure_ne_top (Y.law y.toNNReal) _)
                      rw [h1, measure_univ] at h2
                      simpa using h2
                    exact hcompl
                have h1 : (Y.law y.toNNReal) {ω | Y.process 0 ω ∈ B} = 1 := by
                  have hmeas2 : MeasurableSet {ω | Y.process 0 ω ∈ B} :=
                    (Y.measurable_coordinate 0) hB
                  haveI := Y.probability y.toNNReal
                  have h4 : (Y.law y.toNNReal) {ω | Y.process 0 ω ∈ B} +
                      (Y.law y.toNNReal) {ω | Y.process 0 ω ∈ B}ᶜ =
                      (Y.law y.toNNReal) Set.univ :=
                    MeasureTheory.measure_add_measure_compl hmeas2
                  rw [hnull, measure_univ] at h4
                  simpa using h4
                rw [if_pos hmem]
                exact h1
              · have hsub : {ω | Y.process 0 ω ∈ B} ⊆
                    {ω | Y.process 0 ω ≠ (y.toNNReal : Mass)} := by
                  intro ω hω hcon
                  have hω' : Y.process 0 ω ∈ B := hω
                  rw [hcon, ENNReal.coe_toNNReal hT] at hω'
                  exact hmem hω'
                have hnull : (Y.law y.toNNReal) {ω | Y.process 0 ω ≠ (y.toNNReal : Mass)} = 0 := by
                  rw [MeasureTheory.ae_iff] at hz
                  exact hz
                have h0 : (Y.law y.toNNReal) {ω | Y.process 0 ω ∈ B} = 0 :=
                  measure_mono_null hsub hnull
                rw [if_neg hmem]
                exact h0
            have hQT : Kyprianou.Ch10.tiltedTransition Y 0 y B =
                ∫⁻ m in B, ENNReal.ofReal (m.toReal / y.toReal) ∂ extendedTransition Y 0 y := by
              show (if y = 0 then (Measure.dirac (0 : Mass)) B
                else if y = ⊤ then (Measure.dirac (⊤ : Mass)) B
                else ∫⁻ m in B, ENNReal.ofReal (m.toReal / y.toReal) ∂ extendedTransition Y 0 y) = _
              rw [if_neg h0, if_neg hT]
            rw [hQT, hInt, hmeas]
      have hfin : (∫⁻ ω in A, Kyprianou.Ch10.tiltedTransition Y 0 (Y.process 0 ω) B ∂ C.tilted) =
          C.tilted (A ∩ {ω | Y.process 0 ω ∈ B}) := by
        have hEq : (fun ω => Kyprianou.Ch10.tiltedTransition Y 0 (Y.process 0 ω) B) =
            ({ω | Y.process 0 ω ∈ B}).indicator 1 := by
          funext ω
          rw [hQT0]
          by_cases h : Y.process 0 ω ∈ B <;> simp [h]
        rw [hEq, ← MeasureTheory.lintegral_indicator (hAmb hA) _]
        have hind2 : A.indicator ({ω | Y.process 0 ω ∈ B}.indicator (1 : Ω → ℝ≥0∞)) =
            (A ∩ {ω | Y.process 0 ω ∈ B}).indicator 1 := by
          funext ω
          by_cases hAω : ω ∈ A <;> by_cases hSω : Y.process 0 ω ∈ B <;>
            simp [hAω, hSω]
        have hAS : MeasurableSet (A ∩ {ω | Y.process 0 ω ∈ B}) :=
          (hAmb hA).inter ((Y.measurable_coordinate 0) hB)
        rw [hind2, MeasureTheory.lintegral_indicator hAS (1 : Ω → ℝ≥0∞)]
        simp only [Pi.one_apply, MeasureTheory.setLIntegral_const, one_mul]
      exact hfin.symm
    · -- s = 0 < t: the time-0 history is a.e. trivial under both laws.
      have hY0law : ∀ᵐ ω ∂ Y.law x, Y.process 0 ω = (x : Mass) := by
        rw [MeasureTheory.ae_iff]
        have hmeas : MeasurableSet {ω | Y.process 0 ω = (x : Mass)} :=
          (Y.measurable_coordinate 0) (measurableSet_singleton _)
        have h1 : (Y.law x) {ω | Y.process 0 ω = (x : Mass)} = 1 := Y.starts_at x
        have h2 := MeasureTheory.measure_compl hmeas (measure_ne_top (Y.law x) _)
        rw [h1, measure_univ] at h2
        rw [Set.compl_ofPred] at h2
        simpa using h2
      have hY0tilt : ∀ᵐ ω ∂ C.tilted, Y.process 0 ω = (x : Mass) := by
        rw [MeasureTheory.ae_iff]
        have hne : MeasurableSet[naturalPast Y t] {ω | Y.process 0 ω ≠ (x : Mass)} := by
          have htmp := hCoord (by positivity : (0 : Time) ≤ t) (B := {(x : Mass)}ᶜ)
            (measurableSet_singleton _).compl
          exact htmp
        have h0 : C.tilted {ω | Y.process 0 ω ≠ (x : Mass)} = 0 := by
          rw [hCQ t htpos _ hne]
          have hnull : (Y.law x) {ω | Y.process 0 ω ≠ (x : Mass)} = 0 := by
            have hmeas : MeasurableSet {ω | Y.process 0 ω = (x : Mass)} :=
              (Y.measurable_coordinate 0) (measurableSet_singleton _)
            have h1 : (Y.law x) {ω | Y.process 0 ω = (x : Mass)} = 1 := Y.starts_at x
            have h2 := MeasureTheory.measure_compl hmeas (measure_ne_top (Y.law x) _)
            rw [h1, measure_univ] at h2
            rw [Set.compl_ofPred] at h2
            simpa using h2
          have hmeas : MeasurableSet {ω | Y.process 0 ω ≠ (x : Mass)} :=
            ((Y.measurable_coordinate 0) (measurableSet_singleton _)).compl
          rw [MeasureTheory.withDensity_apply _ hmeas]
          exact MeasureTheory.setLIntegral_measure_zero _ _ hnull
        simpa using h0
      -- Both laws give A the same mass: the time-0 history is a.e. trivial.
      have hAt : C.tilted A = (Y.law x) A := by
        obtain ⟨E₀, hE₀, hEq₀⟩ := by
          have htmp := hA
          unfold naturalPast at htmp
          exact MeasurableSpace.measurableSet_comap.mp htmp
        set π₀ : Ω → ({v : Time // v ≤ 0} → Mass) :=
          fun ω v => Y.process v.1 ω with hπ₀
        set p₀ : ({v : Time // v ≤ 0} → Mass) := fun _ => (x : Mass) with hp₀
        have hπ0law : ∀ᵐ ω ∂ Y.law x, π₀ ω = p₀ := by
          filter_upwards [hY0law] with ω hω
          funext v
          have hv : v.1 = 0 := le_antisymm v.2 (by positivity : (0 : Time) ≤ v.1)
          show Y.process v.1 ω = (x : Mass)
          rw [hv]
          exact hω
        have hπ0tilt : ∀ᵐ ω ∂ C.tilted, π₀ ω = p₀ := by
          filter_upwards [hY0tilt] with ω hω
          funext v
          have hv : v.1 = 0 := le_antisymm v.2 (by positivity : (0 : Time) ≤ v.1)
          show Y.process v.1 ω = (x : Mass)
          rw [hv]
          exact hω
        have hnull_law : (Y.law x) {ω | π₀ ω ≠ p₀} = 0 := by
          rw [MeasureTheory.ae_iff] at hπ0law
          exact hπ0law
        have hnull_tilt : C.tilted {ω | π₀ ω ≠ p₀} = 0 := by
          rw [MeasureTheory.ae_iff] at hπ0tilt
          exact hπ0tilt
        by_cases hp0mem : p₀ ∈ E₀
        · have h1 : (Y.law x) A = 1 := by
            have hae : ∀ᵐ ω ∂ Y.law x, ω ∈ A := by
              filter_upwards [hπ0law] with ω hω
              rw [← hEq₀]
              show π₀ ω ∈ E₀
              rw [hω]
              exact hp0mem
            have hnull : (Y.law x) Aᶜ = 0 := by
              rw [MeasureTheory.ae_iff] at hae
              exact hae
            have hmeas : MeasurableSet A := hAmb hA
            have h4 : (Y.law x) A + (Y.law x) Aᶜ = (Y.law x) Set.univ :=
              MeasureTheory.measure_add_measure_compl hmeas
            rw [hnull, measure_univ] at h4
            simpa using h4
          have h2 : C.tilted A = 1 := by
            have hae : ∀ᵐ ω ∂ C.tilted, ω ∈ A := by
              filter_upwards [hπ0tilt] with ω hω
              rw [← hEq₀]
              show π₀ ω ∈ E₀
              rw [hω]
              exact hp0mem
            have hnull : C.tilted Aᶜ = 0 := by
              rw [MeasureTheory.ae_iff] at hae
              exact hae
            have hmeas : MeasurableSet A := hAmb hA
            have h4 : C.tilted A + C.tilted Aᶜ = C.tilted Set.univ :=
              MeasureTheory.measure_add_measure_compl hmeas
            rw [hnull, measure_univ] at h4
            simpa using h4
          rw [h1, h2]
        · have h1 : (Y.law x) A = 0 := by
            apply measure_mono_null _ hnull_law
            intro ω hω
            rw [← hEq₀] at hω
            exact fun hcon => hp0mem (hcon ▸ hω)
          have h2 : C.tilted A = 0 := by
            apply measure_mono_null _ hnull_tilt
            intro ω hω
            rw [← hEq₀] at hω
            exact fun hcon => hp0mem (hcon ▸ hω)
          rw [h1, h2]
      -- LHS = middle quantity (density at t + restricted Markov, s = 0).
      have hLHS0 : C.tilted (A ∩ {ω | Y.process t ω ∈ B}) =
          ∫⁻ ω in A, ∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
            extendedTransition Y t (Y.process 0 ω) ∂ Y.law x := by
        have := hLHS 0 t A hA B hB (by simpa using htpos)
        simpa only [zero_add] using this
      -- RHS = QT(x,B) * C.tilted A.
      have hRHS0 : (∫⁻ ω in A, Kyprianou.Ch10.tiltedTransition Y t (Y.process 0 ω) B ∂ C.tilted) =
          Kyprianou.Ch10.tiltedTransition Y t (x : Mass) B * C.tilted A := by
        have hconv : (∫⁻ ω in A, Kyprianou.Ch10.tiltedTransition Y t (Y.process 0 ω) B ∂ C.tilted) =
            ∫⁻ ω in A, Kyprianou.Ch10.tiltedTransition Y t (x : Mass) B ∂ C.tilted := by
          apply hsetcongr (hAmb hA)
          filter_upwards [hY0tilt] with ω hω _
          rw [hω]
        rw [hconv, MeasureTheory.setLIntegral_const]
      -- Middle = QT(x,B) * law-x A.
      have hM0 : (∫⁻ ω in A, ∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
            extendedTransition Y t (Y.process 0 ω) ∂ Y.law x) =
          Kyprianou.Ch10.tiltedTransition Y t (x : Mass) B * (Y.law x) A := by
        have hconv : (∫⁻ ω in A, ∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
              extendedTransition Y t (Y.process 0 ω) ∂ Y.law x) =
            ∫⁻ ω in A, ∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
              extendedTransition Y t (x : Mass) ∂ Y.law x := by
          apply hsetcongr (hAmb hA)
          filter_upwards [hY0law] with ω hω _
          rw [hω]
        have hGx : (∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
              extendedTransition Y t (x : Mass)) =
            Kyprianou.Ch10.tiltedTransition Y t (x : Mass) B := by
          show (∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
              extendedTransition Y t (x : Mass)) =
            (if (x : Mass) = 0 then (Measure.dirac (0 : Mass)) B
            else if (x : Mass) = ⊤ then (Measure.dirac (⊤ : Mass)) B
            else ∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : Mass).toReal) ∂
              extendedTransition Y t (x : Mass))
          rw [if_neg (by simpa using hx.ne'), if_neg ENNReal.coe_ne_top]
          congr 1
        rw [hconv, hGx, MeasureTheory.setLIntegral_const]
      rw [hLHS0, hM0, ← hAt]
      exact hRHS0.symm
  · -- 0 < s: main case.
    have hst : 0 < s + t := lt_of_lt_of_le hspos (le_add_of_nonneg_right (by positivity : (0 : Time) ≤ t))
    rw [hLHS s t A hA B hB hst]
    have hRHS : (∫⁻ ω in A, Kyprianou.Ch10.tiltedTransition Y t (Y.process s ω) B ∂ C.tilted) =
        ∫⁻ ω in A, ∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
          extendedTransition Y t (Y.process s ω) ∂ Y.law x := by
      have h1 := hR1 s hspos (fun p => Kyprianou.Ch10.tiltedTransition Y t (p (⟨s, le_refl s⟩ : {v : Time // v ≤ s})) B)
        ((hQTmeas t B hB).comp (measurable_pi_apply (⟨s, le_refl s⟩ : {v : Time // v ≤ s}))) A hA
      have e1 : (∫⁻ ω in A, Kyprianou.Ch10.tiltedTransition Y t (Y.process s ω) B ∂ C.tilted) =
          ∫⁻ ω in A, (fun p => Kyprianou.Ch10.tiltedTransition Y t (p (⟨s, le_refl s⟩ : {v : Time // v ≤ s})) B)
            (fun v => Y.process v.1 ω) ∂ C.tilted := rfl
      have e2 : (∫⁻ ω in A, (fun p => Kyprianou.Ch10.tiltedTransition Y t (p (⟨s, le_refl s⟩ : {v : Time // v ≤ s})) B)
            (fun v => Y.process v.1 ω) ∂ (Y.law x).withDensity (populationDensity Y rho x s)) =
          ∫⁻ ω in A, Kyprianou.Ch10.tiltedTransition Y t (Y.process s ω) B ∂
            (Y.law x).withDensity (populationDensity Y rho x s) := rfl
      have e3 : (∫⁻ ω in A, Kyprianou.Ch10.tiltedTransition Y t (Y.process s ω) B ∂
            (Y.law x).withDensity (populationDensity Y rho x s)) =
          ∫⁻ ω in A, ∫⁻ m in B, ENNReal.ofReal (m.toReal / (x : ℝ)) ∂
            extendedTransition Y t (Y.process s ω) ∂ Y.law x := by
        have hfQT : Measurable (fun ω : Ω =>
            Kyprianou.Ch10.tiltedTransition Y t (Y.process s ω) B) :=
          (hQTmeas t B hB).comp (Y.measurable_coordinate s)
        rw [MeasureTheory.setLIntegral_withDensity_eq_setLIntegral_mul _
          (hDensMeas s) hfQT (hAmb hA)]
        apply hsetcongr (hAmb hA)
        filter_upwards with ω _
        rw [Pi.mul_apply, mul_comm, hDens0 s ω]
        exact hPt t B hB (Y.process s ω)
      rw [e1, h1, e2, e3]
    exact hRHS.symm
