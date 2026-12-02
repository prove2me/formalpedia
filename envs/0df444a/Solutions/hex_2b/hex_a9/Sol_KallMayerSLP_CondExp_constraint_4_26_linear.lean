-- Prove2me | solution 1 for KallMayerSLP.CondExp.constraint_4_26_linear
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:28:27.982505+00:00
-- url     : https://prove2.me/submissions/7861e97b-6275-4ffa-afb6-01d962c99069

-- Hinge-continuity infrastructure adapted from the accepted Apache-2.0
-- RUCVaR.MinFormula.theorem_10 source 6c873573-25a3-4c41-9e5f-789a008b152c.
import Mathlib
import Definitions.hex_7e.hex_dd.Def_StochasticOrders_MeanResidualLife_mrl
import Definitions.hex_56.hex_18.Def_LogConcaveOn
import Definitions.hex_8b.hex_b2.Def_KallMayerSLP_CondExp_rhoCexp
import Definitions.hex_5a.hex_c4.Def_KallMayerSLP_CondExp_mrlInv
import Theorems.hex_1d.hex_f3.Thm_KallMayerSLP_CondExp_proposition_4_4

set_option autoImplicit false
set_option maxHeartbeats 1500000
open MeasureTheory Filter Topology

namespace CVaRProof

open MeasureTheory

noncomputable def lowerQuantile (ν : Measure ℝ) (β : ℝ) : ℝ :=
  sInf {a : ℝ | β ≤ ν.real (Set.Iic a)}

noncomputable def upperQuantile (ν : Measure ℝ) (β : ℝ) : ℝ :=
  sInf {a : ℝ | β < ν.real (Set.Iic a)}

noncomputable def scalarObjective (ν : Measure ℝ) (β a : ℝ) : ℝ :=
  a + (1 - β)⁻¹ * ∫ z, max (z - a) 0 ∂ν

end CVaRProof


namespace CVaRProof

open MeasureTheory

lemma hinge_difference_le (z a b : ℝ) :
    max (z - a) 0 - max (z - b) 0 ≤ |a - b| := by
  have hab : b - a ≤ |a - b| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  have h0 : 0 ≤ |a - b| := abs_nonneg _
  have h1 := le_max_left (z - b) 0
  have h2 := le_max_right (z - b) 0
  apply sub_le_iff_le_add.mpr
  apply max_le <;> linarith

lemma hinge_abs_difference (z a b : ℝ) :
    |max (z - a) 0 - max (z - b) 0| ≤ |a - b| := by
  apply abs_le.mpr
  constructor
  · have h := hinge_difference_le z b a
    rw [abs_sub_comm b a] at h
    linarith
  · exact hinge_difference_le z a b

lemma hinge_chord_lower (z a b : ℝ) (hab : a ≤ b) :
    -(b - a) * (if a < z then 1 else 0) ≤
      max (z - b) 0 - max (z - a) 0 := by
  split_ifs with hz
  · by_cases hzb : b ≤ z
    · rw [max_eq_left (by linarith : 0 ≤ z - b),
        max_eq_left (by linarith : 0 ≤ z - a)]
      ring_nf
      exact le_refl _
    · rw [max_eq_right (by linarith : z - b ≤ 0),
        max_eq_left (by linarith : 0 ≤ z - a)]
      linarith
  · rw [max_eq_right (by linarith : z - b ≤ 0),
      max_eq_right (by linarith : z - a ≤ 0)]
    simp

lemma hinge_chord_upper (z a b : ℝ) (hab : a ≤ b) :
    max (z - b) 0 - max (z - a) 0 ≤
      -(b - a) * (if b ≤ z then 1 else 0) := by
  split_ifs with hz
  · rw [max_eq_left (by linarith : 0 ≤ z - b),
      max_eq_left (by linarith : 0 ≤ z - a)]
    ring_nf
    exact le_refl _
  · rw [max_eq_right (by linarith : z - b ≤ 0)]
    have h := le_max_right (z - a) 0
    simp only [mul_zero]
    linarith

lemma hinge_integrable (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hi : Integrable (fun z : ℝ => z) ν) (a : ℝ) :
    Integrable (fun z => max (z - a) 0) ν := by
  exact (hi.sub (integrable_const a)).sup (integrable_const 0)

end CVaRProof


namespace CVaRProof

open MeasureTheory

lemma hinge_convex (z x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    max (z - (a * x + b * y)) 0 ≤ a * max (z - x) 0 + b * max (z - y) 0 := by
  have hxa := mul_le_mul_of_nonneg_left (le_max_left (z-x) 0) ha
  have hyb := mul_le_mul_of_nonneg_left (le_max_left (z-y) 0) hb
  have hxa0 := mul_nonneg ha (le_max_right (z-x) 0)
  have hyb0 := mul_nonneg hb (le_max_right (z-y) 0)
  have hz := congrArg (fun t : ℝ => t * z) hab
  apply max_le <;> nlinarith

lemma scalarObjective_convex (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℝ => z) ν) {β : ℝ} (hβ : β < 1) :
    ConvexOn ℝ Set.univ (scalarObjective ν β) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := integral_mono (hinge_integrable ν hi (a*x+b*y))
    (((hinge_integrable ν hi x).const_mul a).add ((hinge_integrable ν hi y).const_mul b))
    (fun z => hinge_convex z x y a b ha hb hab)
  simp only [Pi.add_def, integral_add ((hinge_integrable ν hi x).const_mul a)
    ((hinge_integrable ν hi y).const_mul b), integral_const_mul] at h
  have hp : 0 ≤ (1-β)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hβ).le
  have hh := mul_le_mul_of_nonneg_left h hp
  simp only [scalarObjective, smul_eq_mul]
  nlinarith

lemma scalarObjective_continuous (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℝ => z) ν) {β : ℝ} (hβ : β < 1) :
    Continuous (scalarObjective ν β) := by
  exact continuousOn_univ.mp ((scalarObjective_convex ν hi hβ).continuousOn isOpen_univ)

end CVaRProof

namespace Round5DocsMRL
open MeasureTheory ProbabilityTheory StochasticOrders.MeanResidualLife KallMayerSLP.CondExp

theorem rho_eq_mrl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → ℝ) (a : ℝ) : rhoCexp μ (fun ω => a - ξ ω) = mrl μ ξ a := by
  have he : {ω | a - ξ ω < 0} = {ω | a < ξ ω} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  unfold rhoCexp mrl
  simp only [he, measureReal_def, neg_sub]

theorem mrl_hinge_ratio {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → ℝ) (hξ : Measurable ξ) (a : ℝ) :
    mrl μ ξ a = (∫ ω, max (ξ ω - a) 0 ∂μ) / μ.real {ω | a < ξ ω} := by
  have he : MeasurableSet {ω | a < ξ ω} := measurableSet_lt measurable_const hξ
  have hi : (∫ ω in {ω | a < ξ ω}, ξ ω - a ∂μ) = ∫ ω, max (ξ ω - a) 0 ∂μ := by
    rw [← integral_indicator he]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => by
      by_cases h : a < ξ ω
      · simp [Set.indicator_apply, h, max_eq_left (sub_nonneg.mpr h.le)]
      · simp [Set.indicator_apply, h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  unfold mrl
  rw [hi]
  simp only [measureReal_def]
  by_cases h : 0 < (μ {ω | a < ξ ω}).toReal
  · rw [if_pos h]
  · rw [if_neg h]
    have hz : (μ {ω | a < ξ ω}).toReal = 0 :=
      le_antisymm (le_of_not_gt h) ENNReal.toReal_nonneg
    rw [hz, div_zero]

theorem mrl_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → ℝ) (hξ : Measurable ξ) (a : ℝ) : 0 ≤ mrl μ ξ a := by
  rw [mrl_hinge_ratio μ ξ hξ a]
  exact div_nonneg (integral_nonneg fun ω => le_max_right _ _) measureReal_nonneg

theorem mrl_right_continuous {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ξ : Ω → ℝ) (hξ : Measurable ξ) (hint : Integrable ξ μ)
    (a : ℝ) : ContinuousWithinAt (mrl μ ξ) (Set.Ici a) a := by
  letI : IsProbabilityMeasure (μ.map ξ) := μ.isProbabilityMeasure_map hξ.aemeasurable
  have hi : Integrable (fun z : ℝ => z) (μ.map ξ) :=
    (integrable_map_measure (by fun_prop) hξ.aemeasurable).mpr hint
  have hc := CVaRProof.scalarObjective_continuous (μ.map ξ) hi (β := 0) (by norm_num)
  have hH : Continuous (fun t : ℝ => ∫ ω, max (ξ ω - t) 0 ∂μ) := by
    have he : (fun t : ℝ => CVaRProof.scalarObjective (μ.map ξ) 0 t - t) =
        (fun t : ℝ => ∫ ω, max (ξ ω - t) 0 ∂μ) := by
      funext t
      unfold CVaRProof.scalarObjective
      rw [integral_map_of_stronglyMeasurable hξ (by fun_prop)]
      simp
    rw [← he]
    exact hc.sub continuous_id
  have hD (t : ℝ) : μ.real {ω | t < ξ ω} = 1 - cdf (μ.map ξ) t := by
    have he : {ω | t < ξ ω} = ({ω | ξ ω ≤ t})ᶜ := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]
    rw [he, probReal_compl_eq_one_sub (measurableSet_le hξ measurable_const),
      cdf_eq_real, map_measureReal_apply hξ measurableSet_Iic]
    rfl
  have hDc : ContinuousWithinAt (fun t : ℝ => μ.real {ω | t < ξ ω}) (Set.Ici a) a := by
    have h : ContinuousWithinAt (fun t : ℝ => (1 : ℝ) - cdf (μ.map ξ) t)
        (Set.Ici a) a :=
      continuousWithinAt_const.sub ((cdf (μ.map ξ)).right_continuous a)
    exact h.congr (fun t _ => hD t) (hD a)
  by_cases hz : μ.real {ω | a < ξ ω} = 0
  · have hzero (t : ℝ) (ht : a ≤ t) : mrl μ ξ t = 0 := by
      have hDt : μ.real {ω | t < ξ ω} = 0 := by
        apply le_antisymm
        · calc
            μ.real {ω | t < ξ ω} ≤ μ.real {ω | a < ξ ω} :=
              measureReal_mono (fun ω hω => lt_of_le_of_lt ht hω)
            _ = 0 := hz
        · exact measureReal_nonneg
      rw [mrl_hinge_ratio μ ξ hξ t, hDt, div_zero]
    have hconst : ContinuousWithinAt (fun _ : ℝ => (0 : ℝ)) (Set.Ici a) a :=
      continuousWithinAt_const
    exact hconst.congr (fun t ht => hzero t ht) (hzero a le_rfl)
  · have hratio := hH.continuousAt.continuousWithinAt.div hDc hz
    exact hratio.congr (fun t _ => mrl_hinge_ratio μ ξ hξ t) (mrl_hinge_ratio μ ξ hξ a)

theorem antitone_full {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ξ : Ω → ℝ) (hξ : Measurable ξ)
    (hanti : AntitoneOn (mrl μ ξ) {t | 0 < μ {ω | t < ξ ω}}) :
    Antitone (mrl μ ξ) := by
  intro a b hab
  by_cases hb : 0 < μ {ω | b < ξ ω}
  · have ha : 0 < μ {ω | a < ξ ω} := lt_of_lt_of_le hb
      (measure_mono (fun ω hω => lt_of_le_of_lt hab hω))
    exact hanti ha hb hab
  · have hzero : μ {ω | b < ξ ω} = 0 := le_antisymm (le_of_not_gt hb) bot_le
    have hm : mrl μ ξ b = 0 := by simp [mrl, hzero]
    rw [hm]
    exact mrl_nonneg μ ξ hξ a

theorem inverse_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ξ : Ω → ℝ) (hξ : Measurable ξ) (hint : Integrable ξ μ)
    (hanti : Antitone (mrl μ ξ)) (γ a : ℝ) :
    mrl μ ξ a ≤ γ ↔ mrlInv μ ξ γ ≤ (a : EReal) := by
  constructor
  · intro h
    exact sInf_le (show (a : EReal) ∈
      (fun t : ℝ => (t : EReal)) '' {t | mrl μ ξ t ≤ γ} from ⟨a, h, rfl⟩)
  · intro h
    have hlim : Tendsto (mrl μ ξ) (𝓝[>] a) (𝓝 (mrl μ ξ a)) :=
      (mrl_right_continuous μ ξ hξ hint a).mono Set.Ioi_subset_Ici_self
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hlt : mrlInv μ ξ γ < (b : EReal) :=
      lt_of_le_of_lt h (EReal.coe_lt_coe hb)
    change sInf ((fun t : ℝ => (t : EReal)) '' {t | mrl μ ξ t ≤ γ}) < (b : EReal) at hlt
    obtain ⟨u, hu, hub⟩ := sInf_lt_iff.mp hlt
    rcases hu with ⟨t, ht, rfl⟩
    exact (hanti (EReal.coe_lt_coe_iff.mp hub).le).trans ht

end Round5DocsMRL

open MeasureTheory StochasticOrders.MeanResidualLife KallMayerSLP.CondExp

theorem solution {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ξ : Ω → ℝ) (hξ : Measurable ξ) (f : ℝ → ℝ)
    (hdens : μ.map ξ = volume.withDensity (fun y => ENNReal.ofReal (f y)))
    (hlog : ConvexOptimization.LogConcaveOn Set.univ f) (hint : Integrable ξ μ)
    (t : Fin n → ℝ) (γ : ℝ) :
    (∀ x : Fin n → ℝ, rhoCexp μ (fun ω => t ⬝ᵥ x - ξ ω) = mrl μ ξ (t ⬝ᵥ x)) ∧
      ∀ x : Fin n → ℝ, mrl μ ξ (t ⬝ᵥ x) ≤ γ ↔ mrlInv μ ξ γ ≤ ((t ⬝ᵥ x : ℝ) : EReal) := by
  have ha := Round5DocsMRL.antitone_full μ ξ hξ
    (proposition_4_4 μ ξ hξ f hdens hlog hint)
  exact ⟨fun x => Round5DocsMRL.rho_eq_mrl μ ξ (t ⬝ᵥ x),
    fun x => Round5DocsMRL.inverse_iff μ ξ hξ hint ha γ (t ⬝ᵥ x)⟩
