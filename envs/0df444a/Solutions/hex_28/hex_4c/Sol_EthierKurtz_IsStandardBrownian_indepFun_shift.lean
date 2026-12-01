-- Prove2me | solution 1 for EthierKurtz.IsStandardBrownian.indepFun_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:20:03.042151+00:00
-- url     : https://prove2.me/submissions/d91fffb0-cd0f-4131-9fe4-b534fb0e5e5b

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace EthierKurtz

variable {d : ℕ}

theorem IsStandardBrownian.indepFun_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d} (hW : IsStandardBrownian P W)
    (t₀ : ℝ≥0) :
    IndepFun (fun ω t => W (t₀ + t) ω - W t₀ ω) (fun ω (t : Set.Iic t₀) => W t ω) P := by
  obtain ⟨hmeas, -, hBr, hind⟩ := hW
  set U : Fin d → Ω → (ℝ≥0 → ℝ) := fun i ω t => W (t₀ + t) ω i - W t₀ ω i with hU
  set V : Fin d → Ω → (Set.Iic t₀ → ℝ) := fun i ω t => W t ω i with hV
  have hcoordt : ∀ (i : Fin d) (t : ℝ≥0), Measurable (fun ω => W t ω i) := fun i t =>
    (measurable_pi_apply i |>.comp ((PiLp.continuous_ofLp 2 _).measurable)).comp (hmeas t)
  have hSm : Measurable (fun (p : ℝ≥0 → ℝ) (t : ℝ≥0) => p (t₀ + t) - p t₀) :=
    measurable_pi_lambda _ (fun t => (measurable_pi_apply _).sub (measurable_pi_apply _))
  have hRm : Measurable (fun (p : ℝ≥0 → ℝ) (t : Set.Iic t₀) => p t) :=
    measurable_pi_lambda _ (fun t => measurable_pi_apply _)
  have hUm : ∀ i, Measurable (U i) := fun i =>
    measurable_pi_lambda _ (fun t => (hcoordt i _).sub (hcoordt i _))
  have hVm : ∀ i, Measurable (V i) := fun i =>
    measurable_pi_lambda _ (fun t => hcoordt i _)
  have hUind : iIndepFun U P := hind.comp _ (fun _ => hSm)
  have hVind : iIndepFun V P := hind.comp _ (fun _ => hRm)
  have hUVind : iIndepFun (fun i ω => (U i ω, V i ω)) P :=
    hind.comp (fun _ p => ((fun t => p (t₀ + t) - p t₀), (fun (t : Set.Iic t₀) => p t)))
      (fun _ => hSm.prodMk hRm)
  have hpair : ∀ i, P.map (fun ω => (U i ω, V i ω)) = (P.map (U i)).prod (P.map (V i)) := by
    intro i
    have h1 := (hBr i).toIsPreBrownianReal.indepFun_shift t₀
    exact (indepFun_iff_map_prod_eq_prod_map_map (hUm i).aemeasurable (hVm i).aemeasurable).mp h1
  have hjoint : P.map (fun ω i => (U i ω, V i ω)) =
      Measure.pi (fun i => (P.map (U i)).prod (P.map (V i))) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map
      (fun i => ((hUm i).prodMk (hVm i)).aemeasurable)).mp hUVind]
    congr 1
    funext i
    exact hpair i
  have hUbar : P.map (fun ω i => U i ω) = Measure.pi (fun i => P.map (U i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hUm i).aemeasurable)).mp hUind
  have hVbar : P.map (fun ω i => V i ω) = Measure.pi (fun i => P.map (V i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hVm i).aemeasurable)).mp hVind
  have hmp := measurePreserving_arrowProdEquivProdArrow (ℝ≥0 → ℝ) (Set.Iic t₀ → ℝ) (Fin d)
    (fun i => P.map (U i)) (fun i => P.map (V i))
  have hbarind : IndepFun (fun ω i => U i ω) (fun ω i => V i ω) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_lambda _ hUm).aemeasurable
      (measurable_pi_lambda _ hVm).aemeasurable, hUbar, hVbar, ← hmp.map_eq, ← hjoint,
      Measure.map_map (MeasurableEquiv.measurable _)
        (measurable_pi_lambda _ (fun i => (hUm i).prodMk (hVm i)))]
    rfl
  have hφ : Measurable (fun (a : Fin d → ℝ≥0 → ℝ) (t : ℝ≥0) =>
      (WithLp.toLp 2 (fun i => a i t) : SDEState d)) :=
    measurable_pi_lambda _ (fun t => (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_lambda _ (fun i => (measurable_pi_apply t).comp (measurable_pi_apply i))))
  have hψ : Measurable (fun (a : Fin d → Set.Iic t₀ → ℝ) (t : Set.Iic t₀) =>
      (WithLp.toLp 2 (fun i => a i t) : SDEState d)) :=
    measurable_pi_lambda _ (fun t => (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_lambda _ (fun i => (measurable_pi_apply t).comp (measurable_pi_apply i))))
  have := hbarind.comp hφ hψ
  convert this using 1
  · funext ω t
    ext i
    simp [hU]
  · funext ω t
    ext i
    simp [hV]

end EthierKurtz

open EthierKurtz MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → SDEState d}
    (hW : IsStandardBrownian P W) (t₀ : ℝ≥0) :
    IndepFun (fun ω t => W (t₀ + t) ω - W t₀ ω) (fun ω (t : Set.Iic t₀) => W t ω) P :=
  hW.indepFun_shift t₀
