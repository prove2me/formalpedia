-- Prove2me | solution 1 for MarkovScattering.BeamNormalAsymmetry.G_zero
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T05:59:05.753142+00:00
-- url     : https://prove2.me/submissions/c5a1ce97-90bf-478f-b2bc-f32e18cf85f5

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
open MarkovScattering.BeamNormalAsymmetry
open Real Filter Topology

private lemma sin_pos {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi h0 hπ

private lemma aa_pos {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : 0 < aa θ := by
  have : Real.cos θ < 1 := by
    have := Real.sin_pos_of_pos_of_lt_pi h0 hπ
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.cos_le_one θ]
  unfold aa; linarith

private lemma dd_pos {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : 0 < dd θ := by
  have : -1 < Real.cos θ := by
    have := Real.sin_pos_of_pos_of_lt_pi h0 hπ
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.neg_one_le_cos θ]
  unfold dd; linarith

private lemma tan_sq_half {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : Real.tan (θ / 2) ^ 2 = aa θ / dd θ := by
  have hd := dd_pos h0 hπ
  have hc : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have hcos : Real.cos (θ / 2) ^ 2 = dd θ := by unfold dd; rw [hc]; ring
  have hsin : Real.sin (θ / 2) ^ 2 = aa θ := by
    unfold aa; rw [hc]; nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [Real.tan_eq_sin_div_cos, div_pow, hsin, hcos]

theorem solution {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) : G 0 θ = h θ / 2 := by
  have hs := sin_pos h0 hπ
  have ha := aa_pos h0 hπ
  have hd := dd_pos h0 hπ
  have hs2 : Real.sin θ ^ 2 = 4 * aa θ * dd θ := by
    unfold aa dd; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hsum : aa θ + dd θ = 1 := by unfold aa dd; ring
  have hc : Real.cos θ = dd θ - aa θ := by unfold aa dd; ring
  have hl1 : Real.log (Real.tan (θ / 2) ^ 2) = Real.log (aa θ) - Real.log (dd θ) := by
    rw [tan_sq_half h0 hπ, Real.log_div ha.ne' hd.ne']
  have hl2 : Real.log (Real.sin θ ^ 2 / 4) = Real.log (aa θ) + Real.log (dd θ) := by
    rw [hs2]
    have : 4 * aa θ * dd θ / 4 = aa θ * dd θ := by ring
    rw [this, Real.log_mul ha.ne' hd.ne']
  have hR : retOdds θ = 1 / (aa θ * dd θ) := by
    unfold retOdds; rw [hs2]; field_simp
  have hW : W 0 θ = (retOdds θ - 1) ^ 2 := by unfold W; ring
  have hR1 : retOdds θ - 1 = (3 + Real.cos θ ^ 2) / Real.sin θ ^ 2 := by
    unfold retOdds; field_simp; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hden : 0 < 3 + Real.cos θ ^ 2 := by positivity
  unfold G h numer
  rw [hW, hR1, hl1, hl2]
  have hsne := hs.ne'
  field_simp
  rw [hc, hs2]
  have : aa θ = 1 - dd θ := by linarith
  rw [this]
  ring
