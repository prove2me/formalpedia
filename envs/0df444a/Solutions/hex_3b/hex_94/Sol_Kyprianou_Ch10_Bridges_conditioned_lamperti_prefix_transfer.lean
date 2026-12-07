-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.conditioned_lamperti_prefix_transfer
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:51:49.642228+00:00
-- url     : https://prove2.me/submissions/31a9a485-7b03-4374-9098-89d0bb752610

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity
import Theorems.hex_b0.hex_0d.Thm_Kyprianou_Ch10_Bridges_forward_mass_weight_from_marginal_law
import Theorems.hex_c7.hex_f9.Thm_Kyprianou_Ch10_Bridges_stopped_forward_prefix_law
import Theorems.hex_47.hex_23.Thm_Kyprianou_Ch10_Bridges_forward_prefix_agreement_on_alive_clock
import Theorems.hex_e8.hex_af.Thm_Kyprianou_Ch10_Bridges_stopped_levy_density_as_forward_mass
import Theorems.hex_bd.hex_4b.Thm_Kyprianou_Ch10_Bridges_map_weight_from_mapped_density

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Function
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity IsPopulationConditioning populationDensity)
set_option autoImplicit false

theorem solution
    {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    (X : Levy.PositiveJumpPaths ΩX) (hX : Levy.HasLevyLaw X) (Y : CSBPRaw ΩY)
    (x t : Time) (ht : 0 < t) (Q : Measure ΩX) [IsProbabilityMeasure Q]
    (hD : ∀ (r : Time) (E : Set ΩX), 0 < r → MeasurableSet[levyNaturalPast X r] E →
      Q E = ∫⁻ w in E, levyDensity X x r w ∂X.law (x : ℝ))
    (C : Conditioning.CandidateLaw ΩY)
    (hCY : IsPopulationConditioning Y 0 x C) (hQY : Conditioning.HasConditionedProbability C)
    (hm : Measurable (fun w : ΩX => fun s : {s : Time // s ≤ t} =>
      lampertiForward X (fun _ => ⊤) w s.1))
    (hLaw : (X.law (x : ℝ)).map (fun w : ΩX => fun s : {s : Time // s ≤ t} =>
      lampertiForward X (fun _ => ⊤) w s.1) =
      (Y.law x).map (fun w : ΩY => fun s : {s : Time // s ≤ t} => Y.process s.1 w)) :
    Q.map (fun w : ΩX => fun s : {s : Time // s ≤ t} =>
      ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w) (s.1 : Mass)).toNNReal w)) =
    C.tilted.map (fun w : ΩY => fun s : {s : Time // s ≤ t} => Y.process s.1 w) := by
  let P := X.law (x : ℝ)
  let F (w : ΩX) (s : {s : Time // s ≤ t}) := lampertiForward X (fun _ => ⊤) w s.1
  let G (w : ΩY) (s : {s : Time // s ≤ t}) := Y.process s.1 w
  let H (w : ΩX) (s : {s : Time // s ≤ t}) :=
    ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w) (s.1 : Mass)).toNNReal w)
  let e (p : {s : Time // s ≤ t} → Mass) := p ⟨t,le_rfl⟩
  let g (p : {s : Time // s ≤ t} → Mass) := ENNReal.ofReal ((e p).toReal / (x : ℝ))
  let D := g ∘ F
  have hF : Measurable F := hm
  have hG : Measurable G := measurable_pi_lambda _ (fun s => Y.measurable_coordinate s.1)
  have he : Measurable e := measurable_pi_apply _
  have hg : Measurable g := ENNReal.measurable_ofReal.comp ((ENNReal.measurable_toReal.comp he).div_const _)
  have hMarg : P.map (fun w => lampertiForward X (fun _ => ⊤) w t) =
      (Y.law x).map (Y.process t) := by
    change P.map (e ∘ F) = (Y.law x).map (e ∘ G)
    rw [← Measure.map_map he hF, ← Measure.map_map he hG]
    exact congrArg (Measure.map e) hLaw
  have hM := forward_mass_weight_from_marginal_law X Y x t ht C hCY hQY
    ((he.comp hF).aemeasurable) hMarg
  have hStopped : (P.withDensity D).map H = Q.map H :=
    stopped_forward_prefix_law X hX x t Q hD hM
  have hAgree : H =ᵐ[P.withDensity D] F := by
    apply (ae_withDensity_iff (hg.comp hF)).mpr
    apply Eventually.of_forall
    intro w hw
    let σ := Clock.inverse (Clock.reciprocal X.path w) (t : Mass)
    let τ := Levy.firstStrictNegative X.path w
    change ENNReal.ofReal ((lampertiForward X (fun _ => ⊤) w t).toReal / (x : ℝ)) ≠ 0 at hw
    rw [← stopped_levy_density_as_forward_mass X x t w] at hw
    change (if σ = ⊤ then 0 else levyDensity X x σ.toNNReal w) ≠ 0 at hw
    have hFin : σ ≠ ⊤ := by
      intro h
      exact hw (by rw [if_pos h])
    rw [if_neg hFin] at hw
    change (if (σ.toNNReal : Mass) < τ then _ else 0) ≠ 0 at hw
    rw [ENNReal.coe_toNNReal hFin] at hw
    have hLive : σ < τ := by
      by_contra h
      exact hw (by rw [if_neg h])
    exact forward_prefix_agreement_on_alive_clock X w t hFin hLive
  have hY : ((Y.law x).withDensity (g ∘ G)).map G = C.tilted.map G := by
    ext A hA
    have hNat : MeasurableSet[naturalPast Y t] (G ⁻¹' A) :=
      (Measurable.of_comap_le (show MeasurableSpace.comap G inferInstance ≤ naturalPast Y t from le_rfl)) hA
    have hCf : MeasurableSet[C.filtration t] (G ⁻¹' A) := by
      rw [hCY.2.1 t]
      exact hNat
    rw [Measure.map_apply hG hA, Measure.map_apply hG hA,
      withDensity_apply _ (hG hA), hCY.2.2 t _ ht hCf]
    simp [g, e, G, Function.comp_def, populationDensity]
  change Q.map H = C.tilted.map G
  calc
    Q.map H = (P.withDensity D).map H := hStopped.symm
    _ = (P.withDensity D).map F := Measure.map_congr hAgree
    _ = (P.map F).withDensity g := map_weight_from_mapped_density P F hF g hg
    _ = ((Y.law x).map G).withDensity g := congrArg (fun μ => μ.withDensity g) hLaw
    _ = ((Y.law x).withDensity (g ∘ G)).map G := (map_weight_from_mapped_density (Y.law x) G hG g hg).symm
    _ = _ := hY
