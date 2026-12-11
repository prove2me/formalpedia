-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_matched_driver_rewards_clean3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T20:02:16.968121+00:00
-- url     : https://prove2.me/submissions/316383e3-de78-4e2c-b06b-7856541b5c0c

--
-- CLEAN RE-PUBLICATION, THIRD GENERATION (campaign round 59, route B6b).
-- Second generation card : Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_matched_driver_rewards_clean2
-- Original card          : Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_matched_driver_rewards_clean
-- Original proof         : submission 376c46fc-b371-4158-9b76-7493e634175c by pageman (see the second-generation card)
-- Same statement, same mathematics.  Two changes only:
--   (1) this card and its ancestors name the third generation, so that the
--       second-generation decomposition rows are not reproduced;
--   (2) the published preamble no longer names the ORIGINAL module of the
--       chapter-4 exercise45KLS driver.  It names the clean twin
--       (Kyprianou.Ch04.exercise45KLSCanonicalUniformDriverV1_clean), which is the
--       driver the proof actually uses.  The original carried the
--       false-as-typed children in its historical decomposition rows.
-- Attribution: the proof above is the work of pageman.
--

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_83.hex_0a.Thm_Kyprianou_Ch10_ProgenyClock_reflected_driver_two_sided_progeny_discounts_clean3
import Theorems.hex_96.hex_81.Thm_Kyprianou_Ch10_ProgenyClock_strict_lower_clock_measurable
import Theorems.hex_46.hex_85.Thm_Kyprianou_Ch10_Exercise102Repair_strict_upper_clock_measurable
import Theorems.hex_29.hex_9e.Thm_Kyprianou_Ch10_ProgenyClock_population_exit_clocks_are_ae_measurable
import Theorems.hex_62.hex_14.Thm_Kyprianou_Ch10_ProgenyClock_stopped_progeny_ae_measurable_at_ae_measurable_clock
import Theorems.hex_a3.hex_32.Thm_Kyprianou_Ch10_ProgenyClock_extended_progeny_discount_measurable

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace populationSup)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 LowerProgenyExitV3 discountedProgenyV3)

set_option maxHeartbeats 600000

theorem solution {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (X : Levy.PositiveJumpPaths D)
    (x a q : Time) (hx : 0 < x) (hxa : x ≤ a) (W : Time → ℝ)
    (hW : IsScaleFunction T q W) (hc : Continuous W)
    (hR : HasCadlagPaths Y) (hAbs : Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y)
    (hX : Levy.HasLevyLaw X)
    (hLX : HasKilledLaplaceExponent X (fun _ : D => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (pr : D → Ω) (hPr : Measurable pr)
    (hMarginal : (X.law (x : ℝ)).map pr = Y.law x)
    (hAE : ∀ᵐ w ∂X.law (x : ℝ),
      (upcross Y a (pr w) < extinction Y (pr w) ↔ firstAbove X (a : ℝ) w < firstBelow X 0 w) ∧
      (upcross Y a (pr w) < extinction Y (pr w) →
        discountedProgenyV3 Y q (pr w) (upcross Y a (pr w)) = extendedProgenyLaplace q (firstAbove X (a : ℝ) w)) ∧
      (pr w ∈ LowerProgenyExitV3 Y a ↔ firstBelow X 0 w < firstAbove X (a : ℝ) w) ∧
      discountedProgenyV3 Y q (pr w) (extinction Y (pr w)) = extendedProgenyLaplace q (firstBelow X 0 w)) :
    ((∫⁻ w in {w | upcross Y a w < extinction Y w},
        discountedProgenyV3 Y q w (upcross Y a w) ∂Y.law x).toReal =
        scaleZ q W (a-x) - W (a-x) * scaleZ q W a / W a) ∧
    ((∫⁻ w in LowerProgenyExitV3 Y a,
        discountedProgenyV3 Y q w (extinction Y w) ∂Y.law x).toReal =
        W (a-x) / W a) := by
  -- X-side two-sided formulas (Proved donor b940e1ac).
  have hU : Measurable (firstAbove X (a : ℝ)) :=
    Kyprianou.Ch10.Exercise102Repair.strict_upper_clock_measurable X hX (a : ℝ)
  have hN : Measurable (firstBelow X 0) :=
    Kyprianou.Ch10.ProgenyClock.strict_lower_clock_measurable X hX 0
  obtain ⟨hX1, hX2⟩ :=
    Kyprianou.Ch10.ProgenyClock.reflected_driver_two_sided_progeny_discounts_clean3
      X T hX hLX hk hg x a q hx hxa W hW hc hU hN
  -- Split the a.e. coupling into its four conjuncts.
  have h1 : ∀ᵐ w ∂X.law (x : ℝ),
      upcross Y a (pr w) < extinction Y (pr w) ↔
        firstAbove X (a : ℝ) w < firstBelow X 0 w :=
    hAE.mono fun w hw => hw.1
  have h2 : ∀ᵐ w ∂X.law (x : ℝ),
      upcross Y a (pr w) < extinction Y (pr w) →
        discountedProgenyV3 Y q (pr w) (upcross Y a (pr w)) =
          extendedProgenyLaplace q (firstAbove X (a : ℝ) w) :=
    hAE.mono fun w hw => hw.2.1
  have h3 : ∀ᵐ w ∂X.law (x : ℝ),
      pr w ∈ LowerProgenyExitV3 Y a ↔ firstBelow X 0 w < firstAbove X (a : ℝ) w :=
    hAE.mono fun w hw => hw.2.2.1
  have h4 : ∀ᵐ w ∂X.law (x : ℝ),
      discountedProgenyV3 Y q (pr w) (extinction Y (pr w)) =
        extendedProgenyLaplace q (firstBelow X 0 w) :=
    hAE.mono fun w hw => hw.2.2.2
  -- The population clocks are a.e. measurable under Y.law x (Proved 299e20b0).
  obtain ⟨hUpAE, hExAE⟩ :=
    Kyprianou.Ch10.ProgenyClock.population_exit_clocks_are_ae_measurable Y hR hAbs x a
  -- Measurable replacements of the two clocks (equal a.e. under Y.law x).
  obtain ⟨u', hu'm, -, hu'eq⟩ :=
    hUpAE.exists_measurable_nonneg (Filter.Eventually.of_forall fun _ => zero_le)
  obtain ⟨e', he'm, -, he'eq⟩ :=
    hExAE.exists_measurable_nonneg (Filter.Eventually.of_forall fun _ => zero_le)
  -- Transport: push a Y-side set integral through the measurable projection
  -- to an X-side set integral, given a measurable replacement S₀ of S and the
  -- a.e. identifications of the preimage set and of the integrand on it.
  have transport : ∀ (S : Set Ω) (S₀ : Set Ω) (f : Ω → ℝ≥0∞) (S' : Set D)
      (g : D → ℝ≥0∞),
      MeasurableSet S₀ → AEMeasurable f (Y.law x) →
      (∀ᵐ ω ∂Y.law x, ω ∈ S ↔ ω ∈ S₀) →
      (∀ᵐ w ∂X.law (x : ℝ), w ∈ pr ⁻¹' S ↔ w ∈ S') →
      (∀ᵐ w ∂X.law (x : ℝ), w ∈ S' → f (pr w) = g w) →
      (∫⁻ ω in S, f ω ∂Y.law x) = ∫⁻ w in S', g w ∂X.law (x : ℝ) := by
    intro S S₀ f S' g hS₀ hf hSeq hpre hfg
    have hSeqSet : S =ᵐ[Y.law x] S₀ := by
      filter_upwards [hSeq] with ω hω
      exact propext hω
    have hmap : ∀ᵐ ω ∂(X.law (x : ℝ)).map pr, ω ∈ S ↔ ω ∈ S₀ := by
      rw [hMarginal]; exact hSeq
    have hpre0 : ∀ᵐ w ∂X.law (x : ℝ), w ∈ pr ⁻¹' S ↔ w ∈ pr ⁻¹' S₀ :=
      ae_of_ae_map hPr.aemeasurable hmap
    calc (∫⁻ ω in S, f ω ∂Y.law x)
        = ∫⁻ ω in S₀, f ω ∂Y.law x := setLIntegral_congr hSeqSet
      _ = ∫⁻ ω, S₀.indicator f ω ∂Y.law x := (lintegral_indicator hS₀ f).symm
      _ = ∫⁻ ω, S₀.indicator f ω ∂(X.law (x : ℝ)).map pr := by rw [hMarginal]
      _ = ∫⁻ w, (S₀.indicator f) (pr w) ∂X.law (x : ℝ) := by
          apply lintegral_map' _ hPr.aemeasurable
          rw [hMarginal]; exact hf.indicator hS₀
      _ = ∫⁻ w, (pr ⁻¹' S₀).indicator (fun w => f (pr w)) w ∂X.law (x : ℝ) := by
          apply lintegral_congr_ae
          filter_upwards with w
          by_cases hw : pr w ∈ S₀ <;> simp [Set.indicator_apply, hw]
      _ = ∫⁻ w in pr ⁻¹' S₀, f (pr w) ∂X.law (x : ℝ) :=
          lintegral_indicator (hS₀.preimage hPr) _
      _ = ∫⁻ w in pr ⁻¹' S₀, g w ∂X.law (x : ℝ) := by
          apply setLIntegral_congr_fun_ae (hS₀.preimage hPr)
          filter_upwards [hpre, hfg, hpre0] with w hprew hfgw hpre0w hmem
          exact hfgw (hprew.mp (hpre0w.mpr hmem))
      _ = ∫⁻ w in S', g w ∂X.law (x : ℝ) := by
          apply setLIntegral_congr
          filter_upwards [hpre0, hpre] with w h0 h1
          exact propext (h0.symm.trans h1)
  -- Upper exit: integrand and clocks.
  have hStopU : AEMeasurable (fun ω => stoppedProgenyV3 Y ω (upcross Y a ω)) (Y.law x) :=
    Kyprianou.Ch10.ProgenyClock.stopped_progeny_ae_measurable_at_ae_measurable_clock
      Y hR x (upcross Y a) hUpAE
  have hfU : AEMeasurable (fun ω => discountedProgenyV3 Y q ω (upcross Y a ω)) (Y.law x) :=
    (Kyprianou.Ch10.ProgenyClock.extended_progeny_discount_measurable q).comp_aemeasurable'
      hStopU
  have hSeqU : ∀ᵐ ω ∂Y.law x,
      ω ∈ {ω | upcross Y a ω < extinction Y ω} ↔ ω ∈ {ω | u' ω < e' ω} := by
    filter_upwards [hu'eq, he'eq] with ω hu he
    rw [hu, he]
  have hpreU : ∀ᵐ w ∂X.law (x : ℝ),
      w ∈ pr ⁻¹' {ω | upcross Y a ω < extinction Y ω} ↔
        w ∈ {w | firstAbove X (a : ℝ) w < firstBelow X 0 w} := by
    filter_upwards [h1] with w hw
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    exact hw
  have hfgU : ∀ᵐ w ∂X.law (x : ℝ),
      w ∈ {w | firstAbove X (a : ℝ) w < firstBelow X 0 w} →
        (fun ω => discountedProgenyV3 Y q ω (upcross Y a ω)) (pr w) =
          (fun w => extendedProgenyLaplace q (firstAbove X (a : ℝ) w)) w := by
    filter_upwards [h1, h2] with w h1w h2w hmem
    exact h2w (h1w.mpr hmem)
  have hUp : (∫⁻ ω in {ω | upcross Y a ω < extinction Y ω},
        discountedProgenyV3 Y q ω (upcross Y a ω) ∂Y.law x)
      = ∫⁻ w in {w | firstAbove X (a : ℝ) w < firstBelow X 0 w},
        extendedProgenyLaplace q (firstAbove X (a : ℝ) w) ∂X.law (x : ℝ) :=
    transport _ {ω | u' ω < e' ω} _ _ _ (measurableSet_lt hu'm he'm) hfU hSeqU hpreU hfgU
  -- Lower exit: the stopped progeny at the extinction clock is a.e. measurable,
  -- so the lower event admits a measurable replacement too.
  have hStopE : AEMeasurable (fun ω => stoppedProgenyV3 Y ω (extinction Y ω)) (Y.law x) :=
    Kyprianou.Ch10.ProgenyClock.stopped_progeny_ae_measurable_at_ae_measurable_clock
      Y hR x (extinction Y) hExAE
  obtain ⟨s', hs'm, -, hs'eq⟩ :=
    hStopE.exists_measurable_nonneg (Filter.Eventually.of_forall fun _ => zero_le)
  have hfL : AEMeasurable (fun ω => discountedProgenyV3 Y q ω (extinction Y ω)) (Y.law x) :=
    (Kyprianou.Ch10.ProgenyClock.extended_progeny_discount_measurable q).comp_aemeasurable'
      hStopE
  have hSeqL : ∀ᵐ ω ∂Y.law x,
      ω ∈ LowerProgenyExitV3 Y a ↔ ω ∈ {ω | e' ω ≤ u' ω ∧ s' ω < ⊤} := by
    filter_upwards [he'eq, hu'eq, hs'eq] with ω he hu hs
    show (extinction Y ω ≤ upcross Y a ω ∧
        stoppedProgenyV3 Y ω (extinction Y ω) < ⊤) ↔ (e' ω ≤ u' ω ∧ s' ω < ⊤)
    rw [hs, he, hu]
  have hpreL : ∀ᵐ w ∂X.law (x : ℝ),
      w ∈ pr ⁻¹' LowerProgenyExitV3 Y a ↔
        w ∈ {w | firstBelow X 0 w < firstAbove X (a : ℝ) w} := by
    filter_upwards [h3] with w hw
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    exact hw
  have hfgL : ∀ᵐ w ∂X.law (x : ℝ),
      w ∈ {w | firstBelow X 0 w < firstAbove X (a : ℝ) w} →
        (fun ω => discountedProgenyV3 Y q ω (extinction Y ω)) (pr w) =
          (fun w => extendedProgenyLaplace q (firstBelow X 0 w)) w := by
    filter_upwards [h4] with w h4w _
    exact h4w
  have hLo : (∫⁻ ω in LowerProgenyExitV3 Y a,
        discountedProgenyV3 Y q ω (extinction Y ω) ∂Y.law x)
      = ∫⁻ w in {w | firstBelow X 0 w < firstAbove X (a : ℝ) w},
        extendedProgenyLaplace q (firstBelow X 0 w) ∂X.law (x : ℝ) :=
    transport _ {ω | e' ω ≤ u' ω ∧ s' ω < ⊤} _ _ _
      ((measurableSet_le he'm hu'm).inter (measurableSet_lt hs'm measurable_const))
      hfL hSeqL hpreL hfgL
  -- Conclude from the X-side formulas.
  refine ⟨?_, ?_⟩
  · rw [hUp]; exact hX1
  · rw [hLo]; exact hX2
