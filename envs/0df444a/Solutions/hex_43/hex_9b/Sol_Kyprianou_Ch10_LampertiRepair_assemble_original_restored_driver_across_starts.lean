-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.assemble_original_restored_driver_across_starts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:58:04.987878+00:00
-- url     : https://prove2.me/submissions/4a791f3a-5217-432c-948f-2d7ff7b19041

import Theorems.hex_e9.hex_40.Thm_Kyprianou_Ch10_LampertiRepair_raw_path_all_samples_regularization
import Theorems.hex_fb.hex_b6.Thm_Kyprianou_Ch10_LampertiRepair_measurable_disjoint_start_fibres
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.MeasurableSpace.Pi
open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {D Ω : Type} [MeasurableSpace D] [MeasurableSpace Ω]
    (P : ℝ → Measure D) (hP : ∀ x, IsProbabilityMeasure (P x))
    (V : ℝ → Time → D → ℝ) (K : ℝ → D → Mass) (π : ℝ → D → Ω)
    (hV : ∀ x t, Measurable (V x t)) (hK : ∀ x, Measurable (K x)) (hπ : ∀ x, Measurable (π x))
    (hInit : ∀ x, ∀ᵐ w ∂P x, V x 0 w = x)
    (hCadlag : ∀ x, ∀ᵐ w ∂P x,
      (∀ t, ContinuousWithinAt (fun s => V x s w) (Ici t) t) ∧
        ∀ t : Time, 0 < t → ∃ l : ℝ, Tendsto (fun s => V x s w) (𝓝[<] t) (𝓝 l) ∧ l ≤ V x t w)
    (Y : Ω → Time → Option ℝ)
    (hCopy : ∀ x : Time, 0 < x → ∀ᵐ w ∂P (x : ℝ), ∀ t : Time,
      Killing.atLifetime (V (x : ℝ))
        (Killing.firstLifetime (Levy.firstStrictNegative (V (x : ℝ))) (K (x : ℝ))) t w =
        Y (π (x : ℝ) w) t) :
    let S := Sigma (fun _ : ℝ => D)
    ∃ (X : Levy.PositiveJumpPaths S) (ζ : S → Mass) (lift : S → Ω),
      (∀ w t, ContinuousWithinAt (fun s => X.path s w) (Ici t) t) ∧
      Measurable ζ ∧ Measurable lift ∧
      (∀ x : ℝ, (X.law x).map (fun w => (ζ w,fun t => X.path t w)) =
        (P x).map (fun w => (K x w,fun t => V x t w))) ∧
      (∀ x : ℝ, (X.law x).map lift = (P x).map (π x)) ∧
      ∀ x : Time, 0 < x → ∀ᵐ w ∂X.law (x : ℝ), ∀ t : Time,
        Killing.atLifetime X.path (Killing.firstLifetime (Levy.firstStrictNegative X.path) ζ) t w =
          Y (lift w) t := by
  classical
  have H (x : ℝ) := Kyprianou.Ch10.LampertiRepair.raw_path_all_samples_regularization (P x) (V x) x (hV x) (hCadlag x)
  choose U Uleft hU hUV hUR hUL using H
  let S := Sigma (fun _ : ℝ => D)
  let f (t : Time) (w : S) := U w.1 t w.2
  let fl (t : Time) (w : S) := Uleft w.1 t w.2
  let k (w : S) := K w.1 w.2
  let lift (w : S) := π w.1 w.2
  let emb (x : ℝ) : D → S := @Sigma.mk ℝ (fun _ => D) x
  have hEmb (x : ℝ) : MeasurableEmbedding (emb x) :=
    (Kyprianou.Ch10.LampertiRepair.measurable_disjoint_start_fibres (fun (_ : ℝ) (w : D) => w)).1 x
  let law (x : ℝ) := (P x).map (emb x)
  have hLaw (x : ℝ) : IsProbabilityMeasure (law x) := by
    letI := hP x
    exact Measure.isProbabilityMeasure_map (hEmb x).measurable.aemeasurable
  have hf (t : Time) : Measurable (f t) :=
    (Kyprianou.Ch10.LampertiRepair.measurable_disjoint_start_fibres (fun x => U x t)).2 fun x => hU x t
  have hk : Measurable k := (Kyprianou.Ch10.LampertiRepair.measurable_disjoint_start_fibres K).2 hK
  have hl : Measurable lift := (Kyprianou.Ch10.LampertiRepair.measurable_disjoint_start_fibres π).2 hπ
  have hStart (x : ℝ) : law x {w | f 0 w = x} = 1 := by
    letI := hLaw x
    apply (mem_ae_iff_prob_eq_one ((hf 0) (measurableSet_singleton x))).mp
    apply (hEmb x).ae_map_iff.mpr
    filter_upwards [hInit x,hUV x] with w hw he
    change U x 0 w = x
    exact (he 0).trans hw
  let X : Levy.PositiveJumpPaths S :=
    ⟨f,fl,law,hLaw,hf,hStart,fun w t ht => (hUL w.1 w.2 t ht).1,
      fun w t ht => (hUL w.1 w.2 t ht).2⟩
  refine ⟨X,k,lift,fun w t => hUR w.1 w.2 t,hk,hl,?_,?_,?_⟩
  · intro x
    let Obs (w : S) := (k w,fun t => f t w)
    have hObs : Measurable Obs := hk.prodMk (measurable_pi_lambda _ hf)
    change ((P x).map (emb x)).map Obs = _
    rw [Measure.map_map hObs (hEmb x).measurable]
    apply Measure.map_congr
    filter_upwards [hUV x] with w hw
    exact Prod.ext rfl (funext hw)
  · intro x
    change ((P x).map (emb x)).map lift = _
    rw [Measure.map_map hl (hEmb x).measurable]
    rfl
  · intro x hx
    apply (hEmb (x : ℝ)).ae_map_iff.mpr
    filter_upwards [hCopy x hx,hUV (x : ℝ)] with w hw he
    intro t
    have e : Levy.firstStrictNegative X.path (emb (x : ℝ) w) =
        Levy.firstStrictNegative (V (x : ℝ)) w := by
      unfold Levy.firstStrictNegative
      congr 1
      ext z
      change (z ≠ ⊤ ∧ U (x : ℝ) z.toNNReal w < 0) ↔ _
      rw [he] <;> rfl
    change (if (t : Mass) < min (Levy.firstStrictNegative X.path (emb (x : ℝ) w)) (K (x : ℝ) w)
      then some (U (x : ℝ) t w) else none) = Y (π (x : ℝ) w) t
    rw [e,he]
    exact hw t
