-- Prove2me | solution 1 for DynPrincipalAgent.HJB.proposition_4_2_hitting_gaps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T15:52:13.803035+00:00
-- url     : https://prove2.me/submissions/e3dce9e2-1512-44da-8b9f-993f8458322f

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Theorems.hex_6d.hex_a5.Thm_DynPrincipalAgent_HJB_eq_4_27

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
set_option linter.unusedSectionVars false

namespace LB

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma Λ_pos (hM : M.A22) : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.Λ₀_ge_one

lemma fC_meas (hM : M.A22) (θ : Θ) : Measurable (fun s => M.f θ s M.C₀) :=
  hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma fC_bounds (hM : M.A22) (θ : Θ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) :
    -M.Λ₀ ≤ M.f θ r M.C₀ ∧ M.f θ r M.C₀ ≤ -(1 / M.Λ₀) := by
  have h1 := hM.f_le θ r hr M.C₀ le_rfl
  have h2 := hM.f_C₀_ge θ r hr
  refine ⟨h2, ?_⟩
  have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  linarith

lemma fC_ii (hM : M.A22) (θ : Θ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M.T) :
    IntervalIntegrable (fun s => M.f θ s M.C₀) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := M.Λ₀) (by simp)
    (fC_meas M hM θ).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun r hr => ?_
  have := fC_bounds M hM θ ⟨le_trans ha hr.1, le_trans hr.2 hb⟩
  have hp : 0 < 1 / M.Λ₀ := by have := Λ_pos M hM; positivity
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]

lemma Lbar_sub (hM : M.A22) (θ : Θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M.T) :
    M.Lbar θ t - M.Lbar θ s = -∫ r in s..t, M.f θ r M.C₀ := by
  unfold Model.Lbar
  rw [← intervalIntegral.integral_add_adjacent_intervals (fC_ii M hM θ hs hst ht)
    (fC_ii M hM θ (le_trans hs hst) ht le_rfl)]
  ring

theorem Lbar_bilip (hM : M.A22) (θ : Θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M.T) :
    (t - s) / M.Λ₀ ≤ M.Lbar θ t - M.Lbar θ s ∧ M.Lbar θ t - M.Lbar θ s ≤ M.Λ₀ * (t - s) := by
  rw [Lbar_sub M hM θ hs hst ht]
  have hi := fC_ii M hM θ hs hst ht
  have hb : ∀ r ∈ Icc s t, -M.Λ₀ ≤ M.f θ r M.C₀ ∧ M.f θ r M.C₀ ≤ -(1 / M.Λ₀) :=
    fun r hr => fC_bounds M hM θ ⟨le_trans hs hr.1, le_trans hr.2 ht⟩
  have up : (∫ r in s..t, M.f θ r M.C₀) ≤ ∫ r in s..t, -(1 / M.Λ₀) :=
    intervalIntegral.integral_mono_on hst hi intervalIntegrable_const fun r hr => (hb r hr).2
  have lo : (∫ r in s..t, -M.Λ₀) ≤ ∫ r in s..t, M.f θ r M.C₀ :=
    intervalIntegral.integral_mono_on hst intervalIntegrable_const hi fun r hr => (hb r hr).1
  simp only [intervalIntegral.integral_const, smul_eq_mul] at up lo
  constructor
  · have : (t - s) / M.Λ₀ = (t - s) * (1 / M.Λ₀) := by ring
    linarith
  · linarith

end LB
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q42e

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- **Proof of Proposition 4.2 (ii), Step 3, p. 26: the gaps at the two hitting times.** With
`δ' = Λ₁ δ + 2 T ρ(δ)` and the time-shifted utility `X̂_s` of (4.23):
(a) at the time `τ̄` where `X̂_s = L̄^θ_{s+δ} − δ'`, one has `L̄^θ_s − X_s ≤ 2δ'`;
(b) at the time `τ̲` where `X_s = L̲^θ_s`, one has `X̂_s − L̲^θ_s ≤ 2Tρ(δ)` and
`X̂_s + δ' − L̲^θ_{s+δ} ≤ 2δ'`. -/
theorem gaps (hM : M.A22) (h31 : M.A31) {Ω : Type} (t : ℝ≥0) (x δ : ℝ) (hδ : 0 ≤ δ)
    (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ≥0) (hts : t ≤ s) (hsδ : (s : ℝ) + δ ≤ M.T)
    (hη : ∀ r : ℝ≥0, t ≤ r → r ≤ s → η r ω ≤ M.C₀)
    (hint : IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) s))
    (hint' : IntegrableOn (fun r : ℝ => M.f θ (r + δ) (η r.toNNReal ω) +
      M.H θ (r + δ) (Z r.toNNReal ω)) (Icc (t : ℝ) s)) :
    ((x - (∫ r in Icc (t : ℝ) s, (M.f θ (r + δ) (η r.toNNReal ω) +
        M.H θ (r + δ) (Z r.toNNReal ω))) + (J s ω - J t ω)) =
        M.Lbar θ (s + δ) - (M.Λ₁ * δ + 2 * M.T * M.ρ δ) →
      M.Lbar θ s - M.fwd θ t x η Z J s ω ≤ 2 * (M.Λ₁ * δ + 2 * M.T * M.ρ δ)) ∧
    (M.fwd θ t x η Z J s ω = M.Lund θ s →
      (x - (∫ r in Icc (t : ℝ) s, (M.f θ (r + δ) (η r.toNNReal ω) +
        M.H θ (r + δ) (Z r.toNNReal ω))) + (J s ω - J t ω)) - M.Lund θ s ≤ 2 * M.T * M.ρ δ ∧
      (x - (∫ r in Icc (t : ℝ) s, (M.f θ (r + δ) (η r.toNNReal ω) +
        M.H θ (r + δ) (Z r.toNNReal ω))) + (J s ω - J t ω)) + (M.Λ₁ * δ + 2 * M.T * M.ρ δ) -
        M.Lund θ (s + δ) ≤ 2 * (M.Λ₁ * δ + 2 * M.T * M.ρ δ)) := by
  have hρ0 : 0 ≤ M.ρ δ := le_trans hδ (hM.modulus.ge_self δ hδ)
  have hΛ1 := h31.Λ₁_pos
  have hs0 : (0 : ℝ) ≤ s := NNReal.coe_nonneg _
  have h := eq_4_27 M θ hM t x δ hδ η Z J ω s hts hsδ hη hint hint'
  have h1 := abs_le.1 h.1
  have h2 := h.2
  have hΛδ : 0 ≤ M.Λ₁ * δ := mul_nonneg hΛ1.le hδ
  refine ⟨fun hup => ?_, fun hlow => ⟨?_, ?_⟩⟩
  · have hbl := (LB.Lbar_bilip M hM θ hs0 (by linarith : (s : ℝ) ≤ s + δ) hsδ).1
    have hΛ := LB.Λ_pos M hM
    have : 0 ≤ ((s : ℝ) + δ - s) / M.Λ₀ := div_nonneg (by linarith) hΛ.le
    linarith [h1.1, h1.2]
  · linarith [h1.1, h1.2]
  · have hlip := h31.Lund_lip θ (s + δ) ⟨by linarith, hsδ⟩ s ⟨hs0, by linarith⟩
    rw [show (s : ℝ) + δ - s = δ by ring, abs_of_nonneg hδ] at hlip
    have hl := (abs_le.1 hlip).1
    linarith [h1.1, h1.2]

end Q42e
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) {Ω : Type} (t : ℝ≥0) (x δ : ℝ) (hδ : 0 ≤ δ)
    (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ≥0) (hts : t ≤ s) (hsδ : (s : ℝ) + δ ≤ M.T)
    (hη : ∀ r : ℝ≥0, t ≤ r → r ≤ s → η r ω ≤ M.C₀)
    (hint : IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) s))
    (hint' : IntegrableOn (fun r : ℝ => M.f θ (r + δ) (η r.toNNReal ω) +
      M.H θ (r + δ) (Z r.toNNReal ω)) (Icc (t : ℝ) s)) :
    ((x - (∫ r in Icc (t : ℝ) s, (M.f θ (r + δ) (η r.toNNReal ω) +
        M.H θ (r + δ) (Z r.toNNReal ω))) + (J s ω - J t ω)) =
        M.Lbar θ (s + δ) - (M.Λ₁ * δ + 2 * M.T * M.ρ δ) →
      M.Lbar θ s - M.fwd θ t x η Z J s ω ≤ 2 * (M.Λ₁ * δ + 2 * M.T * M.ρ δ)) ∧
    (M.fwd θ t x η Z J s ω = M.Lund θ s →
      (x - (∫ r in Icc (t : ℝ) s, (M.f θ (r + δ) (η r.toNNReal ω) +
        M.H θ (r + δ) (Z r.toNNReal ω))) + (J s ω - J t ω)) - M.Lund θ s ≤ 2 * M.T * M.ρ δ ∧
      (x - (∫ r in Icc (t : ℝ) s, (M.f θ (r + δ) (η r.toNNReal ω) +
        M.H θ (r + δ) (Z r.toNNReal ω))) + (J s ω - J t ω)) + (M.Λ₁ * δ + 2 * M.T * M.ρ δ) -
        M.Lund θ (s + δ) ≤ 2 * (M.Λ₁ * δ + 2 * M.T * M.ρ δ)) :=
  DynPrincipalAgent.HJB.Q42e.gaps M θ hM h31 t x δ hδ η Z J ω s hts hsδ hη hint hint'
