-- Prove2me | solution 1 for AnalystRanking.Revelation.claim_6_A_ii_sigmaDot_convexity
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:42.753474+00:00
-- url     : https://prove2.me/submissions/c2be07ea-d1c8-40a3-a1f0-083541c8bc0a

import Mathlib
import Definitions.hex_a4.hex_71.Def_AnalystRanking_Revelation_sigmaDot
import Definitions.hex_53.hex_77.Def_AnalystRanking_Revelation_rhoBar
import Definitions.hex_50.hex_fb.Def_AnalystRanking_Revelation_phiBar

open AnalystRanking.Revelation

private noncomputable def signPoly (γ ρ q : ℝ) : ℝ :=
  (2 * γ - 1) * q * (1 - q) + (1 - 2 * q) * (ρ * γ * (1 - γ))

private lemma sigmaLow_neg_iff (γ ρ φ q : ℝ) (hχ : 0 < ρ * γ * (1 - γ))
    (hφ : 1 < φ) (hq : 0 < q) (hq' : q < 1) :
    deriv (fun x => (sigmaDot γ ρ x q).2) φ < 0 ↔ 0 < signPoly γ ρ q := by
  let χ := ρ * γ * (1 - γ)
  let A := q * (γ ^ 2 + χ) + (1 - q) * ((1 - γ) ^ 2 + χ)
  let B := q * ((1 - γ) ^ 2 + χ) + (1 - q) * (γ ^ 2 + χ)
  let C := γ * (1 - γ) - χ
  let D := A * B - C ^ 2
  have hD : 0 < D := by
    rw [show D = (2 * γ - 1) ^ 2 * q * (1 - q) + χ by
      dsimp only [D, A, B, C]; ring]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (sq_nonneg _) hq.le) (sub_nonneg.mpr hq'.le)) hχ
  let N := fun x : ℝ => (q * (1 - γ) * x - (1 - q) * γ) * A -
    (q * γ * x - (1 - q) * (1 - γ)) * C
  let n := q * (1 - γ) * A - q * γ * C
  have hn : HasDerivAt N n φ := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' φ).const_mul (q * (1 - γ))).sub_const ((1 - q) * γ)).mul_const A).fun_sub
        ((((hasDerivAt_id' φ).const_mul (q * γ)).sub_const ((1 - q) * (1 - γ))).mul_const C)
  have hd : HasDerivAt (fun x => (x - 1) * D) D φ := by
    simpa only [one_mul] using ((hasDerivAt_id' φ).sub_const 1).mul_const D
  have hne : (φ - 1) * D ≠ 0 := (mul_pos (sub_pos.mpr hφ) hD).ne'
  have hnum : n * (φ - 1) - N φ = signPoly γ ρ q := by
    dsimp only [n, N, A, C, χ, signPoly]
    ring
  change deriv (fun x => 1 - N x / ((x - 1) * D)) φ < 0 ↔ _
  rw [((hn.fun_div hd hne).const_sub 1).deriv, neg_lt_zero,
    div_pos_iff_of_pos_right (sq_pos_of_ne_zero hne), ← mul_assoc, ← sub_mul,
    hnum, mul_pos_iff_of_pos_right hD]

theorem solution (γ ρ φ : ℝ) (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1)
    (hρ1 : ρ ≤ 1) (hφ : 1 < φ) (hρbar : rhoBar γ < ρ) (hφbar : phiBar γ ρ ≤ φ) :
    ∃! qdd : ℝ, (γ ≤ qdd ∧ qdd < 1) ∧ (γ < qdd ↔ ρ < 1) ∧
      ∀ q : ℝ, 0 < q → q < 1 →
        (q < qdd → deriv (fun φ' => (sigmaDot γ ρ φ' q).2) φ < 0) ∧
        (qdd ≤ q → 0 ≤ deriv (fun φ' => (sigmaDot γ ρ φ' q).2) φ) := by
  have hg : 0 < γ := by linarith
  have ha : 0 < 2 * γ - 1 := by linarith
  have hr : 0 < ρ := by
    apply lt_trans _ hρbar
    exact sub_pos.mpr ((div_lt_one (by positivity : 0 < 2 * γ)).mpr (by linarith))
  have hχ := mul_pos (mul_pos hr hg) (sub_pos.mpr hγ2)
  have hγval : signPoly γ ρ γ = (2 * γ - 1) * γ * (1 - γ) * (1 - ρ) := by
    unfold signPoly
    ring
  have hfac := mul_pos (mul_pos ha hg) (sub_pos.mpr hγ2)
  have hleft : 0 ≤ signPoly γ ρ γ := by
    rw [hγval]
    exact mul_nonneg hfac.le (sub_nonneg.mpr hρ1)
  have hright : signPoly γ ρ 1 < 0 := by
    rw [show signPoly γ ρ 1 = -(ρ * γ * (1 - γ)) by unfold signPoly; ring]
    exact neg_lt_zero.mpr hχ
  have hc : Continuous (signPoly γ ρ) := by unfold signPoly; fun_prop
  obtain ⟨t, ⟨hgt, ht1⟩, ht⟩ := intermediate_value_Icc' hγ2.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (signPoly γ ρ 1) (signPoly γ ρ γ) from ⟨hright.le, hleft⟩)
  have ht0 := hg.trans_le hgt
  have htlt : t < 1 := ht1.lt_of_ne (by rintro rfl; exact hright.ne ht)
  have hsign (q : ℝ) (hq : 0 < q) : 0 < signPoly γ ρ q ↔ q < t := by
    have hfactor : t * signPoly γ ρ q =
        (t - q) * ((2 * γ - 1) * q * t + ρ * γ * (1 - γ)) + q * signPoly γ ρ t := by
      unfold signPoly
      ring
    rw [← mul_pos_iff_of_pos_left ht0, hfactor, ht, mul_zero, add_zero,
      mul_pos_iff_of_pos_right (add_pos (mul_pos (mul_pos ha hq) ht0) hχ), sub_pos]
  have hder (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
      deriv (fun x => (sigmaDot γ ρ x q).2) φ < 0 ↔ q < t :=
    (sigmaLow_neg_iff γ ρ φ q hχ hφ hq hq').trans (hsign q hq)
  refine ⟨t, ⟨⟨hgt, htlt⟩, ?_, ?_⟩, ?_⟩
  · rw [← hsign γ hg, hγval, mul_pos_iff_of_pos_left hfac, sub_pos]
  · intro q hq hq'
    exact ⟨(hder q hq hq').mpr, fun h => le_of_not_gt fun hneg =>
      h.not_gt ((hder q hq hq').mp hneg)⟩
  · rintro s ⟨⟨hgs, hs1⟩, _, hs⟩
    have hs0 := hg.trans_le hgs
    apply le_antisymm
    · exact le_of_not_gt fun h =>
        (lt_irrefl t) ((hder t ht0 htlt).mp ((hs t ht0 htlt).1 h))
    · exact le_of_not_gt fun h =>
        ((hs s hs0 hs1).2 le_rfl).not_gt ((hder s hs0 hs1).mpr h)
