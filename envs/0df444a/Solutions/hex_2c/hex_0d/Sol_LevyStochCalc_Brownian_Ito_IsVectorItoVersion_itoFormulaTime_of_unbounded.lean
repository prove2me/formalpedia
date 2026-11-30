-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.IsVectorItoVersion.itoFormulaTime_of_unbounded
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:22:55.809621+00:00
-- url     : https://prove2.me/submissions/d1aea83c-b923-4da6-8334-79185c5c4d8e

import Definitions.hex_80.hex_70.Def_LevyStochCalc_Brownian_VectorItoTimeAug_F001
import Definitions.hex_2b.hex_82.Def_LevyStochCalc_Ito_ItoFormulaTimeUnbounded_F000
import Theorems.hex_d4.hex_fb.Thm_LevyStochCalc_Brownian_Ito_IsVectorItoVersion_timeAug
import Theorems.hex_6d.hex_8f.Thm_LevyStochCalc_Brownian_Ito_stochasticIntegralBrownian_ae_zero
namespace LevyStochCalc.Brownian.Ito
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
universe u
section TimeFormula
open LevyStochCalc.Brownian.Multidim
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n d : ℕ} {W : Multidim.MultidimBrownianMotion P d}
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
  {hcoord : ∀ k : Fin d, IsBrownianFiltration (W.W k) ℱ}
  {H : Fin n → Fin d → Ω → ℝ → ℝ}
  {hHm : ∀ p k, Measurable (Function.uncurry (H p k))}
  {hHp : ∀ p k, Probability.ProgressivelyMeasurable ℱ (H p k)}
  {hHs : ∀ (p : Fin n) (k : Fin d) (T : ℝ), 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
    (‖H p k ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤}
  {X₀ : Ω → Fin n → ℝ} {bdrift : Fin n → Ω → ℝ → ℝ} {X : ℝ → Ω → Fin n → ℝ}
theorem _root_.solution
    (h : IsVectorItoVersion W ℱ hcoord H hHm hHp hHs X₀ bdrift X)
    (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ 0 ≤ ℱ t)
    (hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    (hX₀ : ∀ q : Fin n, Measurable[ℱ 0] fun ω => X₀ ω q)
    (hbm : ∀ q, Measurable (Function.uncurry (bdrift q)))
    (hbp : ∀ q, Probability.ProgressivelyMeasurable ℱ (bdrift q))
    (hbq : ∀ (q : Fin n) (T' : ℝ), 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖bdrift q ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {f : (Fin (n + 1) → ℝ) → ℝ} {f' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    {f'' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    (hf : ∀ z, HasFDerivAt f (f' z) z) (hf' : ∀ z, HasFDerivAt f' (f'' z) z)
    (hfC : ContDiff ℝ 2 f)
    (hmg : ∀ (q : Fin n) (k : Fin d), Measurable (Function.uncurry fun ω s =>
      coordDeriv f' q.succ (timeAugProcess X s ω) * H q k ω s))
    (hpg : ∀ (q : Fin n) (k : Fin d), Probability.ProgressivelyMeasurable ℱ
      fun ω s => coordDeriv f' q.succ (timeAugProcess X s ω) * H q k ω s)
    (hqg : ∀ (q : Fin n) (k : Fin d) (T' : ℝ), 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖coordDeriv f' q.succ (timeAugProcess X s ω) * H q k ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {T : ℝ} (hT : 0 < T) :
    (fun ω : Ω => f (timeAugProcess X T ω) - f (timeAugProcess X 0 ω)) =ᵐ[P] fun ω : Ω =>
      (∫ s in Set.Ioc (0 : ℝ) T, coordDeriv f' 0 (timeAugProcess X s ω) ∂volume)
        + (∑ q : Fin n, ∫ s in Set.Ioc (0 : ℝ) T,
            coordDeriv f' q.succ (timeAugProcess X s ω) * bdrift q ω s ∂volume)
        + (∑ q : Fin n, ∑ k : Fin d, stochasticIntegralBrownian (W.W k) ℱ (hcoord k)
            (fun ω s => coordDeriv f' q.succ (timeAugProcess X s ω) * H q k ω s)
            (hmg q k) (hpg q k) (hqg q k) T ω)
        + 1 / 2 * ∑ q : Fin n, ∑ q' : Fin n, ∫ s in Set.Ioc (0 : ℝ) T,
            coordDeriv₂ f'' q.succ q'.succ (timeAugProcess X s ω)
              * ∑ k : Fin d, H q k ω s * H q' k ω s ∂volume := by
  classical
  have hmgA := measurable_timeAugWeight f' X H hmg
  have hpgA := progressivelyMeasurable_timeAugWeight f' X H ℱ hpg
  have hqgA := sq_timeAugWeight f' X H hqg
  have hq0 : ∀ T' : ℝ, 0 < T' → ∫⁻ _ω : Ω, ∫⁻ _s in Set.Icc (0 : ℝ) T',
      (‖(0 : ℝ)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤ := by
    intro T' _
    simp
  have hSI0 : ∀ k : Fin d, stochasticIntegralBrownian (W.W k) ℱ (hcoord k)
      (fun ω s => coordDeriv f' (0 : Fin (n + 1)) (timeAugProcess X s ω)
        * timeAugDiffusion H 0 k ω s) (hmgA 0 k) (hpgA 0 k) (hqgA 0 k) T =ᵐ[P] 0 := by
    intro k
    have heq : (fun ω s => coordDeriv f' (0 : Fin (n + 1)) (timeAugProcess X s ω)
        * timeAugDiffusion H 0 k ω s) = fun (_ : Ω) (_ : ℝ) => (0 : ℝ) := by
      funext ω s
      simp [timeAugDiffusion]
    rw [stochasticIntegralBrownian_congr_fun (W.W k) ℱ (hcoord k) heq (hmgA 0 k) (hpgA 0 k)
      (hqgA 0 k) measurable_const (Probability.progressivelyMeasurable_const ℱ (0 : ℝ)) hq0 T]
    exact stochasticIntegralBrownian_ae_zero (W.W k) ℱ (hcoord k) _ _ _ T
  have hform := itoFormula_of_unbounded W ℱ hcoord (h.timeAug) hℱ0 hnull
    (measurable_timeAugInit hX₀) (measurable_timeAugDrift bdrift hbm)
    (progressivelyMeasurable_timeAugDrift bdrift ℱ hbp) (sq_timeAugDrift bdrift hbq)
    hfC hf hf' hmgA hpgA hqgA hT
  filter_upwards [hform, MeasureTheory.ae_all_iff.mpr hSI0] with ω hω hz
  rw [hω]
  have hA : (∑ p : Fin (n + 1), ∫ s in Set.Ioc (0 : ℝ) T,
        coordDeriv f' p (timeAugProcess X s ω) * timeAugDrift bdrift p ω s ∂volume)
      = (∫ s in Set.Ioc (0 : ℝ) T, coordDeriv f' 0 (timeAugProcess X s ω) ∂volume)
        + ∑ q : Fin n, ∫ s in Set.Ioc (0 : ℝ) T,
            coordDeriv f' q.succ (timeAugProcess X s ω) * bdrift q ω s ∂volume := by
    rw [Fin.sum_univ_succ]
    congr 1
    simp [timeAugDrift]
  have hbridge : ∀ (q : Fin n) (k : Fin d),
      stochasticIntegralBrownian (W.W k) ℱ (hcoord k)
          (fun ω s => coordDeriv f' q.succ (timeAugProcess X s ω)
            * timeAugDiffusion H q.succ k ω s)
          (hmgA q.succ k) (hpgA q.succ k) (hqgA q.succ k) T ω
        = stochasticIntegralBrownian (W.W k) ℱ (hcoord k)
          (fun ω s => coordDeriv f' q.succ (timeAugProcess X s ω) * H q k ω s)
          (hmg q k) (hpg q k) (hqg q k) T ω := by
    intro q k
    have heq : (fun ω s => coordDeriv f' q.succ (timeAugProcess X s ω)
          * timeAugDiffusion H q.succ k ω s)
        = fun ω s => coordDeriv f' q.succ (timeAugProcess X s ω) * H q k ω s := by
      funext ω s
      simp [timeAugDiffusion]
    exact congrFun (stochasticIntegralBrownian_congr_fun (W.W k) ℱ (hcoord k) heq
      (hmgA q.succ k) (hpgA q.succ k) (hqgA q.succ k) (hmg q k) (hpg q k) (hqg q k) T) ω
  have hB' : (∑ p : Fin (n + 1), ∑ k : Fin d, stochasticIntegralBrownian (W.W k) ℱ (hcoord k)
        (fun ω s => coordDeriv f' p (timeAugProcess X s ω) * timeAugDiffusion H p k ω s)
        (hmgA p k) (hpgA p k) (hqgA p k) T ω)
      = ∑ q : Fin n, ∑ k : Fin d, stochasticIntegralBrownian (W.W k) ℱ (hcoord k)
          (fun ω s => coordDeriv f' q.succ (timeAugProcess X s ω) * H q k ω s)
          (hmg q k) (hpg q k) (hqg q k) T ω := by
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun k _ => hz k, zero_add]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => hbridge q k
  have hC' : (∑ p : Fin (n + 1), ∑ p' : Fin (n + 1), ∫ s in Set.Ioc (0 : ℝ) T,
        coordDeriv₂ f'' p p' (timeAugProcess X s ω)
          * ∑ k : Fin d, timeAugDiffusion H p k ω s * timeAugDiffusion H p' k ω s ∂volume)
      = ∑ q : Fin n, ∑ q' : Fin n, ∫ s in Set.Ioc (0 : ℝ) T,
          coordDeriv₂ f'' q.succ q'.succ (timeAugProcess X s ω)
            * ∑ k : Fin d, H q k ω s * H q' k ω s ∂volume := by
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun p' _ => by simp [timeAugDiffusion], zero_add]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fin.sum_univ_succ]
    rw [show (∫ s in Set.Ioc (0 : ℝ) T, coordDeriv₂ f'' q.succ 0 (timeAugProcess X s ω)
        * ∑ k : Fin d, timeAugDiffusion H q.succ k ω s * timeAugDiffusion H 0 k ω s ∂volume)
        = 0 from by simp [timeAugDiffusion], zero_add]
    exact Finset.sum_congr rfl fun q' _ => by simp [timeAugDiffusion]
  rw [hA, hB', hC']
end TimeFormula
end LevyStochCalc.Brownian.Ito
