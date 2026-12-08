-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.bounded_stopping_path_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:50:40.992582+00:00
-- url     : https://prove2.me/submissions/426deaed-6af4-4b97-b7c9-8666649fe9f4

import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic
import Theorems.hex_68.hex_cd.Thm_AvramDividend_Classical_bounded_stopping_dyadic_grid_approximation
import Theorems.hex_ac.hex_6f.Thm_Noba2018_Periodic_Bridges_finite_grid_glue_restricted_law
import Theorems.hex_5c.hex_e1.Thm_Noba2018_Periodic_Bridges_common_law_of_almost_sure_limit
open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω I E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    [PseudoMetricSpace E] [SecondCountableTopology E] [BorelSpace E] (P : Measure Ω) [IsFiniteMeasure P]
    (ν : Measure (I → E)) [IsFiniteMeasure ν] (𝓕 : Filtration ℝ≥0 mΩ)
    (Y : ℝ≥0 → Ω → I → E)
    (hYm : Measurable (fun z : ℝ≥0×Ω => Y z.1 z.2))
    (hYr : ∀ w i s, ContinuousWithinAt (fun t => Y t w i) (Ici s) s)
    (hLaw : ∀ s B, MeasurableSet[𝓕 s] B → (P.restrict B).map (Y s) = P B • ν)
    (S : Ω → ℝ≥0) (hmS : Measurable S)
    (hS : IsStoppingTime 𝓕 (fun w => (S w : WithTop ℝ≥0)))
    (M : ℝ≥0) (hM : ∀ w, S w ≤ M)
    (A : Set Ω) (hA : ∀ s : ℝ≥0, MeasurableSet[𝓕 s] (A ∩ {w | S w ≤ s})) :
    (P.restrict A).map (fun w => Y (S w) w) = P A • ν := by
  classical
  let G (U : Ω → ℝ≥0) (w : Ω) := Y (U w) w
  have hmG (U : Ω → ℝ≥0) (hU : Measurable U) : Measurable (G U) :=
    hYm.comp (hU.prodMk measurable_id)
  obtain ⟨D,grid,hD,hCell,hLower,hConv⟩ := bounded_stopping_dyadic_grid_approximation 𝓕 S hS M hM
  have hmD (n : ℕ) : Measurable (D n) := by
    intro B hB
    have H : D n ⁻¹' B = ⋃ s ∈ (grid n).filter (fun s => s ∈ B), {w | D n w = s} := by
      classical
      ext w
      simp only [mem_preimage,mem_iUnion,Finset.mem_filter,mem_setOf_eq,exists_prop]
      constructor
      · intro wB
        exact ⟨D n w,⟨hD n w,wB⟩,rfl⟩
      · rintro ⟨s,⟨_,hs⟩,rfl⟩
        exact hs
    rw [H]
    exact (grid n).filter (fun s => s∈B) |>.measurableSet_biUnion (fun s hs =>
      𝓕.le _ _ (hCell n s (Finset.mem_filter.mp hs).1))
  have hC (n : ℕ) (s : ℝ≥0) (hs : s ∈ grid n) :
      MeasurableSet[𝓕 s] (A ∩ {w | D n w = s}) := by
    have H : A ∩ {w | D n w = s} =
        (A ∩ {w | S w ≤ s}) ∩ {w | D n w = s} := by
      ext w
      constructor
      · rintro ⟨hw,he⟩
        exact ⟨⟨hw,he ▸ hLower w n⟩,he⟩
      · exact fun H => ⟨H.1.1,H.2⟩
    rw [H]
    exact (hA s).inter (hCell n s hs)
  have hGrid (n : ℕ) : (P.restrict A).map (G (D n)) = P A • ν :=
    Noba2018.Periodic.Bridges.finite_grid_glue_restricted_law P ν Y
      (fun s => hYm.comp (measurable_const.prodMk measurable_id))
      (D n) (grid n) (hD n) A (hmG _ (hmD n))
      (fun s hs => 𝓕.le _ _ (hC n s hs)) (fun s hs => hLaw _ _ (hC n s hs))
  let μ := (P.restrict A).map (G S)
  let ξ := P A • ν
  letI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have hTotal : μ univ = ξ univ := by
    have H := congrArg (fun Q : Measure (I → E) => Q univ) (hGrid 0)
    rw [Measure.map_apply (hmG _ (hmD 0)) MeasurableSet.univ, preimage_univ] at H
    simpa [μ,ξ,Measure.map_apply (hmG _ hmS) MeasurableSet.univ] using H
  change μ = ξ
  apply ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders _ hTotal
  intro C hC
  rcases (mem_measurableCylinders C).1 hC with ⟨J,B,hB,rfl⟩
  let f (z : I → E) (i : J) := z i.val
  have hf : Measurable f := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hFn (k : ℕ) : Measurable (f ∘ G (D k)) := hf.comp (hmG _ (hmD k))
  have hFS : Measurable (f ∘ G S) := hf.comp (hmG _ hmS)
  let κ := ξ.map f
  letI : IsFiniteMeasure ξ := by
    refine ⟨?_⟩
    rw [← hTotal]
    exact measure_lt_top _ _
  letI : IsFiniteMeasure κ := Measure.isFiniteMeasure_map _ _
  have hp (k : ℕ) : (P.restrict A).map (f ∘ G (D k)) = κ := by
    have he := congrArg (Measure.map f) (hGrid k)
    rw [Measure.map_map hf (hmG _ (hmD k))] at he
    exact he
  have hCV : ∀ᵐ w ∂P.restrict A, Tendsto (fun n => (f ∘ G (D n)) w) atTop (𝓝 ((f ∘ G S) w)) := by
    refine Eventually.of_forall (fun w => tendsto_pi_nhds.mpr fun i => ?_)
    have hd : Tendsto (fun n => D n w) atTop (𝓝[Ici (S w)] (S w)) :=
      tendsto_nhdsWithin_iff.2 ⟨hConv w,Eventually.of_forall (hLower w)⟩
    exact (hYr w i.val (S w)).tendsto.comp hd
  have Q : (P.restrict A).map (f ∘ G S) = κ :=
    Noba2018.Periodic.Bridges.common_law_of_almost_sure_limit _ κ
      (fun n => f ∘ G (D n)) (f ∘ G S) hFn hFS hp hCV
  have H := congrArg (fun Q : Measure (J → E) => Q B) Q
  rw [← Measure.map_map hf (hmG _ hmS), Measure.map_apply hf hB,show κ = ξ.map f from rfl,
    Measure.map_apply hf hB] at H
  exact H
