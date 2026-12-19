-- Prove2me | solution 1 for ReputationExit.signal_cdf_concentration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:13:33.30684+00:00
-- url     : https://prove2.me/submissions/23cf4922-d2de-4f1c-a74f-02acaa1925d8

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit.T9C

open MeasureTheory Set Filter Topology

noncomputable section

/-- `Q(t) = ∫_{-∞}^t q`. -/
def Qc (q : ℝ → ℝ) (t : ℝ) : ℝ := ∫ e in Iic t, q e

lemma attack_cutoff (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (x θ : ℝ) :
    G.attackMass ς (RegimeGame.cutoff x).1 θ = Qc G.q ((x - θ) / ς) := by
  unfold RegimeGame.attackMass RegimeGame.cutoff Qc
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
  congr 1; funext e
  simp only [Set.indicator, Set.mem_Iio]
  have : θ + ς * e < x ↔ e < (x - θ) / ς := by
    rw [lt_div_iff₀ hς]; constructor <;> intro h <;> linarith
  by_cases h : e < (x - θ) / ς
  · rw [if_pos (this.2 h), if_pos h, one_mul]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h, zero_mul]

lemma Qc_top {q : ℝ → ℝ} (hqi : Integrable q) (hq1 : ∫ x, q x = 1) :
    Tendsto (Qc q) atTop (𝓝 1) := by
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := q) (s := fun t : ℝ => Iic t)
    (fun t => measurableSet_Iic) (fun a b hab => Iic_subset_Iic.2 hab)
    (by rw [iUnion_Iic]; exact hqi.integrableOn)
  rw [iUnion_Iic, setIntegral_univ, hq1] at h
  exact h

lemma Qc_bot {q : ℝ → ℝ} : Tendsto (Qc q) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

end

end ReputationExit.T9C

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- **Signals concentrate on the state** (proof of Theorem 2, p. 36: "`F_x(·|θ)` converges to
`δ_θ` as `ς → 0`"): the conditional probability `F_x(t|θ)` that a signal lies below `t` — equal to
the attack mass at `θ` of the cutoff profile `1{x < t}` — tends to `1` if `θ < t` and to `0` if
`θ > t`. -/
theorem signal_cdf_concentration_main (G : RegimeGame) (hqi : Integrable G.q)
    (hq1 : ∫ x, G.q x = 1) (t θ : ℝ) :
    (θ < t → Tendsto (fun ς => G.attackMass ς (RegimeGame.cutoff t).1 θ) (𝓝[>] 0) (𝓝 1)) ∧
    (t < θ → Tendsto (fun ς => G.attackMass ς (RegimeGame.cutoff t).1 θ) (𝓝[>] 0) (𝓝 0)) := by
  have hev : (fun ς => T9C.Qc G.q ((t - θ) / ς)) =ᶠ[𝓝[>] 0]
      (fun ς => G.attackMass ς (RegimeGame.cutoff t).1 θ) := by
    filter_upwards [self_mem_nhdsWithin] with ς hς
    exact (T9C.attack_cutoff G hς t θ).symm
  have hinv : Tendsto (fun ς : ℝ => ς⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  constructor
  · intro h
    have hR : Tendsto (fun ς : ℝ => (t - θ) / ς) (𝓝[>] 0) atTop := by
      simp_rw [div_eq_mul_inv]; exact hinv.const_mul_atTop (by linarith)
    exact ((T9C.Qc_top hqi hq1).comp hR).congr' hev
  · intro h
    have hR : Tendsto (fun ς : ℝ => (t - θ) / ς) (𝓝[>] 0) atBot := by
      simp_rw [div_eq_mul_inv]; exact hinv.const_mul_atTop_of_neg (by linarith)
    exact (T9C.Qc_bot.comp hR).congr' hev

end ReputationExit

open ReputationExit MeasureTheory Set Filter Topology in
theorem solution (G : RegimeGame) (hqi : Integrable G.q)
    (hq1 : ∫ x, G.q x = 1) (t θ : ℝ) :
    (θ < t → Tendsto (fun ς => G.attackMass ς (RegimeGame.cutoff t).1 θ) (𝓝[>] 0) (𝓝 1)) ∧
    (t < θ → Tendsto (fun ς => G.attackMass ς (RegimeGame.cutoff t).1 θ) (𝓝[>] 0) (𝓝 0)) :=
  ReputationExit.signal_cdf_concentration_main G hqi hq1 t θ
