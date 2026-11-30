-- Prove2me | solution 1 for NullConeCap.abel_mass_diverges
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:20:33.337061+00:00
-- url     : https://prove2.me/submissions/4c433288-8222-4df2-a5f5-475d88111fff

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
open Filter
open scoped Topology



namespace NullConeCap
open Filter
open scoped Topology
noncomputable section

def abelMass (w : ℕ → ℝ) (q : ℝ) := ∑' n, q ^ n * w n

theorem abel_mass_bounds {w : ℕ → ℝ} {q m : ℝ} (hq : 0 ≤ q) (h1 : q < 1)
    (hm : 0 < m) (floor : ∀ n, m ≤ w n) (upper : ∀ n, w n ≤ 1) :
    Summable (fun n => q ^ n * w n) ∧ m / (1-q) ≤ abelMass w q ∧
    abelMass w q ≤ 1 / (1-q) := by
  have geo := hasSum_geometric_of_lt_one hq h1
  have up (n : ℕ) : q ^ n * w n ≤ q ^ n := by
    simpa using mul_le_mul_of_nonneg_left (upper n) (pow_nonneg hq n)
  have series : Summable (fun n => q ^ n * w n) := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg hq n) (hm.le.trans (floor n))) up geo.summable
  refine ⟨series, ?_, ?_⟩
  · have h := (geo.mul_left m).summable.tsum_le_tsum
      (fun n => by simpa [mul_comm m] using mul_le_mul_of_nonneg_left (floor n) (pow_nonneg hq n)) series
    simpa only [HasSum.tsum_eq (geo.mul_left m), div_eq_mul_inv, abelMass] using h
  · simpa only [geo.tsum_eq, one_div, abelMass] using (series.tsum_le_tsum up geo.summable)

/-- Damping makes every reflected mass finite but cannot give a finite
undamped limit on an infinite family whose Gaussian weights have a floor. -/
theorem checked_abel_mass_diverges {w : ℕ → ℝ} {m : ℝ} (hm : 0 < m)
    (floor : ∀ n, m ≤ w n) (upper : ∀ n, w n ≤ 1) :
    Tendsto (abelMass w) (𝓝[<] (1 : ℝ)) atTop := by
  apply tendsto_atTop.2
  intro B
  let D := max B 0 + 1
  have hD : 0 < D := by dsimp [D]; linarith [le_max_right B 0]
  have near : ∀ᶠ q in 𝓝[<] (1 : ℝ), 1 - m/D < q :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (sub_lt_self _ (div_pos hm hD)))
  have pos : ∀ᶠ q in 𝓝[<] (1 : ℝ), 0 < q :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  have below : ∀ᶠ q in 𝓝[<] (1 : ℝ), q < 1 := self_mem_nhdsWithin
  filter_upwards [near, pos, below] with q hn hq h1
  have hmul := (lt_div_iff₀ hD).mp (show 1-q < m/D by linarith only [hn])
  have lower : D ≤ m/(1-q) := (le_div_iff₀ (sub_pos.mpr h1)).2 (by simpa [mul_comm] using hmul.le)
  exact (show B ≤ D by dsimp [D]; linarith [le_max_left B 0]).trans
    (lower.trans (abel_mass_bounds hq.le h1 hm floor upper).2.1)

end
end NullConeCap

theorem solution {w : ℕ → ℝ} {m : ℝ} (hm : 0 < m)
    (floor : ∀ n, m ≤ w n) (upper : ∀ n, w n ≤ 1) :
    Tendsto (fun q : ℝ => ∑' n, q ^ n * w n) (𝓝[<] (1 : ℝ)) atTop := by
  exact NullConeCap.checked_abel_mass_diverges hm floor upper
