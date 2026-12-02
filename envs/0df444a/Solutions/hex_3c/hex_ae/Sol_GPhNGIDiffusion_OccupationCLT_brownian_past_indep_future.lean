-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.brownian_past_indep_future
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:38:18.575154+00:00
-- url     : https://prove2.me/submissions/3cc96878-3787-4c59-a981-1ac3b0df6492

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT.IndepWork

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

lemma meas_coord {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : ∀ t, Measurable (B t))
    (t : ℝ≥0) (i : Fin d) : Measurable (fun ω => B t ω i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hB t)

/-- Coordinatewise form: the future increments of all coordinates are independent of the
past of all coordinates. -/
lemma indepFun_coords (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hB : EthierKurtz.IsStandardBrownian P B)
    (s : ℝ≥0) :
    IndepFun (fun ω (i : Fin d) (t : ℝ≥0) => B (s + t) ω i - B s ω i)
      (fun ω (i : Fin d) (t : Set.Iic s) => B t ω i) P := by
  obtain ⟨hmeas, _hcont, hbm, hind⟩ := hB
  set Fi : Fin d → Ω → (ℝ≥0 → ℝ) := fun i ω t => B (s + t) ω i - B s ω i with hFi
  set Gi : Fin d → Ω → (Set.Iic s → ℝ) := fun i ω t => B t ω i with hGi
  have hWi : ∀ i, Measurable (fun ω (t : ℝ≥0) => B t ω i) :=
    fun i => measurable_pi_lambda _ (fun t => meas_coord hmeas t i)
  set φ : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) × (Set.Iic s → ℝ) :=
    fun w => (fun t => w (s + t) - w s, fun t => w t) with hφ
  have hφm : Measurable φ := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_lambda _ (fun t => (measurable_pi_apply _).sub (measurable_pi_apply _))
    · exact measurable_pi_lambda _ (fun t => measurable_pi_apply _)
  have hFm : ∀ i, Measurable (Fi i) := fun i =>
    measurable_pi_lambda _ (fun t => (meas_coord hmeas _ i).sub (meas_coord hmeas _ i))
  have hGm : ∀ i, Measurable (Gi i) := fun i =>
    measurable_pi_lambda _ (fun t => meas_coord hmeas _ i)
  -- independence of the pairs across coordinates
  have hpair : iIndepFun (fun i ω => (Fi i ω, Gi i ω)) P := by
    have := hind.comp (fun _ => φ) (fun _ => hφm)
    exact this
  have hFind : iIndepFun Fi P := by
    have := hind.comp (fun _ => fun w : ℝ≥0 → ℝ => (fun t => w (s + t) - w s))
      (fun _ => measurable_pi_lambda _ (fun t => (measurable_pi_apply _).sub (measurable_pi_apply _)))
    exact this
  have hGind : iIndepFun Gi P := by
    have := hind.comp (fun _ => fun w : ℝ≥0 → ℝ => (fun t : Set.Iic s => w t))
      (fun _ => measurable_pi_lambda _ (fun t => measurable_pi_apply _))
    exact this
  -- independence within each coordinate (weak Markov property)
  have hwithin : ∀ i, IndepFun (Fi i) (Gi i) P := fun i =>
    (hbm i).toIsPreBrownianReal.indepFun_shift s
  have hlaw_pair : ∀ i, P.map (fun ω => (Fi i ω, Gi i ω)) = (P.map (Fi i)).prod (P.map (Gi i)) :=
    fun i => (indepFun_iff_map_prod_eq_prod_map_map (hFm i).aemeasurable
      (hGm i).aemeasurable).1 (hwithin i)
  have hlawΨ : P.map (fun ω i => (Fi i ω, Gi i ω)) =
      Measure.pi (fun i => (P.map (Fi i)).prod (P.map (Gi i))) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hFm i).prodMk (hGm i)).aemeasurable)).1 hpair]
    congr 1
    funext i
    exact hlaw_pair i
  have hlawF : P.map (fun ω i => Fi i ω) = Measure.pi (fun i => P.map (Fi i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hFm i).aemeasurable)).1 hFind
  have hlawG : P.map (fun ω i => Gi i ω) = Measure.pi (fun i => P.map (Gi i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hGm i).aemeasurable)).1 hGind
  have hΨm : Measurable (fun ω i => (Fi i ω, Gi i ω)) :=
    measurable_pi_lambda _ (fun i => (hFm i).prodMk (hGm i))
  have hFFm : Measurable (fun ω i => Fi i ω) := measurable_pi_lambda _ hFm
  have hGGm : Measurable (fun ω i => Gi i ω) := measurable_pi_lambda _ hGm
  rw [indepFun_iff_map_prod_eq_prod_map_map hFFm.aemeasurable hGGm.aemeasurable]
  have hmp := measurePreserving_arrowProdEquivProdArrow (ℝ≥0 → ℝ) (Set.Iic s → ℝ) (Fin d)
    (fun i => P.map (Fi i)) (fun i => P.map (Gi i))
  have hcomp : (fun ω => ((fun i => Fi i ω), (fun i => Gi i ω))) =
      (MeasurableEquiv.arrowProdEquivProdArrow (ℝ≥0 → ℝ) (Set.Iic s → ℝ) (Fin d)) ∘
        (fun ω i => (Fi i ω, Gi i ω)) := by
    funext ω; rfl
  rw [show (fun ω => ((fun i => Fi i ω), (fun i => Gi i ω))) =
      (fun ω => ((fun (i : Fin d) (t : ℝ≥0) => B (s + t) ω i - B s ω i),
        (fun (i : Fin d) (t : Set.Iic s) => B t ω i))) from rfl] at hcomp
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) hΨm, hlawΨ, hmp.map_eq]
  rw [← hlawF, ← hlawG]

/-- The natural past of `B` at time `s` is independent of the future increments
`(B_{s+u} − B_s)_{u ≥ 0}` (all coordinates). -/
theorem past_indep_future (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hB : EthierKurtz.IsStandardBrownian P B)
    (s : ℝ≥0) :
    Indep (⨆ r : Set.Iic s, MeasurableSpace.comap (B r.1) inferInstance)
      (MeasurableSpace.comap (fun ω (p : ℝ≥0 × Fin d) => B (s + p.1) ω p.2 - B s ω p.2)
        inferInstance) P := by
  have h := indepFun_coords P B hB s
  rw [IndepFun_iff_Indep] at h
  have h' := h.symm
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h' ?_) ?_
  · refine iSup_le fun r => ?_
    -- B r = Φ ∘ G
    set Φ : (Fin d → Set.Iic s → ℝ) → EuclideanSpace ℝ (Fin d) :=
      fun z => WithLp.toLp 2 (fun i => z i r) with hΦ
    have hΦm : Measurable Φ := by
      refine (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp ?_
      exact measurable_pi_lambda _ (fun i => (measurable_pi_apply r).comp (measurable_pi_apply i))
    have heq : B r.1 = Φ ∘ (fun ω (i : Fin d) (t : Set.Iic s) => B t ω i) := by
      funext ω; simp [hΦ]
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hΦm.comap_le
  · set Ψ : (Fin d → ℝ≥0 → ℝ) → (ℝ≥0 × Fin d → ℝ) := fun z p => z p.2 p.1 with hΨ
    have hΨm : Measurable Ψ :=
      measurable_pi_lambda _ (fun p => (measurable_pi_apply p.1).comp (measurable_pi_apply p.2))
    have heq : (fun ω (p : ℝ≥0 × Fin d) => B (s + p.1) ω p.2 - B s ω p.2) =
        Ψ ∘ (fun ω (i : Fin d) (t : ℝ≥0) => B (s + t) ω i - B s ω i) := by
      funext ω p; simp [hΨ]
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hΨm.comap_le

end GPhNGIDiffusion.OccupationCLT.IndepWork

theorem solution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hB : EthierKurtz.IsStandardBrownian P B)
    (s : ℝ≥0) :
    Indep (⨆ r : Set.Iic s, MeasurableSpace.comap (B r.1) inferInstance)
      (MeasurableSpace.comap (fun ω (p : ℝ≥0 × Fin d) => B (s + p.1) ω p.2 - B s ω p.2)
        inferInstance) P :=
  GPhNGIDiffusion.OccupationCLT.IndepWork.past_indep_future P B hB s
