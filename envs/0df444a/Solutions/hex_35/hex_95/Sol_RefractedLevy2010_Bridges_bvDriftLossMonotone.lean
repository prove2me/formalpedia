-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvDriftLossMonotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:08:21.529005+00:00
-- url     : https://prove2.me/submissions/a6c9459a-134d-4f98-bd04-a38bd5a0bda7

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_ca.hex_1f.Thm_AvramDividend_Classical_bv_actual_levy_drift_upper_ae_fixed_time
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation) :
    ∀ᵐ ω ∂P, Monotone (fun t : ℝ≥0 => (t : ℝ)*X.drift - X.X t ω) := by
  let D (t : ℝ≥0) (ω : Ω) := (t : ℝ)*X.drift - X.X t ω
  have hincr (s t : ℝ≥0) (hst : s ≤ t) : ∀ᵐ ω ∂P, D s ω ≤ D t ω := by
    have hh := (X.stationaryIncrements s t hst).symm.ae_snd
      (p := fun z => z ≤ ((t-s : ℝ≥0) : ℝ)*X.drift)
      (measurableSet_Iic : MeasurableSet (Iic (((t-s : ℝ≥0) : ℝ)*X.drift))) -- orient below
    have H := bv_actual_levy_drift_upper_ae_fixed_time X hBV (t-s)
    have hX : ∀ᵐ ω ∂P, X.X t ω-X.X s ω ≤ ((t-s : ℝ≥0) : ℝ)*X.drift :=
      hh H
    filter_upwards [hX] with ω hω
    simp only [D]
    rw [NNReal.coe_sub hst] at hω
    linarith
  let dy (n k : ℕ) : ℝ≥0 := (k : ℝ≥0)/(2 : ℝ≥0)^n
  have hAll : ∀ᵐ ω ∂P, ∀ n k j : ℕ,
      dy n k ≤ dy n j → D (dy n k) ω ≤ D (dy n j) ω := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => ae_all_iff.mpr fun j => ?_
    by_cases h : dy n k ≤ dy n j
    · exact (hincr _ _ h).mono fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [hAll] with ω hω
  intro s t hst
  let K (u : ℝ≥0) (n : ℕ) := Nat.ceil ((u : ℝ)*(2 : ℝ)^n)
  have hLim (u : ℝ≥0) : Tendsto (fun n => D (dy n (K u n)) ω) atTop (𝓝 (D u ω)) := by
    have hD : ContinuousWithinAt (fun y => D y ω) (Ici u) u :=
      (NNReal.continuous_coe.mul continuous_const).continuousWithinAt.sub (X.rightCont ω u)
    refine hD.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨dyadic_ceiling_nnreal_tendsto u,Eventually.of_forall fun n => dyadic_ceiling_time_ge_nnreal u n⟩)
  refine le_of_tendsto_of_tendsto (hLim s) (hLim t) (Eventually.of_forall fun n => ?_)
  apply hω n _ _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  dsimp [K]
  exact (Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (show (s : ℝ) ≤ (t : ℝ) from hst) (by positivity : 0 ≤ (2 : ℝ)^n)))
