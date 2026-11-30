-- Prove2me | solution 1 for NCGchk.graviton_pair_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T03:20:19.295242+00:00
-- url     : https://prove2.me/submissions/170368f9-2e1e-4837-bebb-5b9a5845e440

import Theorems.hex_aa.hex_c1.Thm_NullConeGravity_graviton_pair_connected_oscillator
import Mathlib.Analysis.PSeries

open Filter
open scoped BigOperators Topology

private theorem pair_norm {s : ℝ} (hs : 0 < s) (k : ℕ) :
    ‖NullConeGravity.pairTerm s k‖ = (1 / (k + 1 : ℝ) ^ 2) / (2 * s ^ 2) := by
  have hphase : ‖Complex.exp (-2 * Complex.I * (k + 1 : ℂ) / (s : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, Complex.div_ofReal_re]
    norm_num [Complex.mul_re, Complex.mul_im]
  have hvar : 0 ≤ NullConeGravity.radialVar s k := by
    unfold NullConeGravity.radialVar
    positivity
  rw [NullConeGravity.pairTerm, norm_mul, norm_mul, norm_pow, Complex.norm_two,
    Complex.norm_of_nonneg hvar, hphase, mul_one]
  unfold NullConeGravity.radialVar
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [ne_of_gt hs, hk]

theorem solution (s : ℝ) (hs : 0 < s) :
    Summable (fun k : ℕ => ‖NullConeGravity.pairTerm s k‖) ∧
    NullConeGravity.pairAmplitude s =
      NullConeGravity.dilog (Complex.exp (-2 * Complex.I / (s : ℂ))) / (2 * (s : ℂ) ^ 2) := by
  have hp : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hs' : Summable (fun k : ℕ => 1 / (k + 1 : ℝ) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hp
  have habs : Summable (fun k : ℕ => ‖NullConeGravity.pairTerm s k‖) :=
    (hs'.div_const (2 * s ^ 2)).congr (fun k => (pair_norm hs k).symm)
  refine ⟨habs, ?_⟩
  obtain ⟨_, hentries, hlimit⟩ := NullConeGravity.graviton_pair_connected_oscillator hs
  have hclosed : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, NullConeGravity.pairTerm s k) atTop
      (𝓝 (NullConeGravity.dilog (Complex.exp (-2 * Complex.I / (s : ℂ))) / (2 * (s : ℂ) ^ 2))) := by
    simpa only [hentries] using hlimit
  exact tendsto_nhds_unique habs.of_norm.hasSum.tendsto_sum_nat hclosed
