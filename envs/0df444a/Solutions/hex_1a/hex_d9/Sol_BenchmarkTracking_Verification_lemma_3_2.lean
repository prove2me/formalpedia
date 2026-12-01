-- Prove2me | solution 1 for BenchmarkTracking.Verification.lemma_3_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:23:24.555221+00:00
-- url     : https://prove2.me/submissions/37385c89-67dd-4538-aa37-8ff716a3cf75
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE
import Theorems.hex_c1.hex_2b.Thm_BenchmarkTracking_Verification_ell_quadratic_root
import Theorems.hex_2e.hex_15.Thm_BenchmarkTracking_Verification_eq_3_9_solves_3_8
import Theorems.hex_f3.hex_55.Thm_BenchmarkTracking_Verification_appendixA_f_closed_form
import Theorems.hex_cb.hex_11.Thm_BenchmarkTracking_Verification_appendixA_psi_closed_form

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

private theorem sol38_congr {d : ℕ} (M : Params d) (ρ : ℝ) (l l' : ℝ → ℝ → ℝ)
    (h : ∀ r z, 0 ≤ r → 0 ≤ z → l r z = l' r z) (hl : IsClassicalSol38 M ρ l) :
    IsClassicalSol38 M ρ l' := by
  obtain ⟨hc, hpde, hN⟩ := hl
  have e1 : ∀ r z, 0 ≤ r → 0 ≤ z → pd2₁ l (Ici 0) r z = pd2₁ l' (Ici 0) r z := by
    intro r z hr hz
    exact derivWithin_congr (fun a ha => (h a z ha hz).symm) (h r z hr hz).symm |>.symm
  have e2 : ∀ r z, 0 ≤ r → 0 ≤ z → pd2₂ l (Ici 0) r z = pd2₂ l' (Ici 0) r z := by
    intro r z hr hz
    exact derivWithin_congr (fun b hb => (h r b hr hb).symm) (h r z hr hz).symm |>.symm
  have e11 : ∀ r z, 0 ≤ r → 0 ≤ z →
      pd2₁ (pd2₁ l (Ici 0)) (Ici 0) r z = pd2₁ (pd2₁ l' (Ici 0)) (Ici 0) r z := by
    intro r z hr hz
    exact derivWithin_congr (fun a ha => (e1 a z ha hz).symm) (e1 r z hr hz).symm |>.symm
  have e22 : ∀ r z, 0 ≤ r → 0 ≤ z →
      pd2₂ (pd2₂ l (Ici 0)) (Ici 0) r z = pd2₂ (pd2₂ l' (Ici 0)) (Ici 0) r z := by
    intro r z hr hz
    exact derivWithin_congr (fun b hb => (e2 r b hr hb).symm) (e2 r z hr hz).symm |>.symm
  have e12 : ∀ r z, 0 ≤ r → 0 ≤ z →
      pd2₂ (pd2₁ l (Ici 0)) (Ici 0) r z = pd2₂ (pd2₁ l' (Ici 0)) (Ici 0) r z := by
    intro r z hr hz
    exact derivWithin_congr (fun b hb => (e1 r b hr hb).symm) (e1 r z hr hz).symm |>.symm
  refine ⟨?_, ?_, ?_⟩
  · refine hc.congr ?_
    rintro ⟨r, z⟩ ⟨hr, hz⟩
    exact (h r z hr hz).symm
  · intro r z hr hz
    have := hpde r z hr hz
    rw [e11 r z hr.le hz.le, e1 r z hr.le hz.le, e22 r z hr.le hz.le, e2 r z hr.le hz.le,
      e12 r z hr.le hz.le, h r z hr.le hz.le] at this
    exact this
  · intro z hz
    rw [← e1 0 z le_rfl hz]
    exact hN z hz

end BenchmarkTracking.Verification

open BenchmarkTracking.Verification

theorem solution {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρp : M.alpha ^ 2 * M.p / (2 * (1 - M.p)) < ρ)
    (hρ : M.alpha ^ 2 * |M.p| / (2 * (1 - M.p)) + M.muZ < ρ) (hZ : M.kappa2 < M.muZ)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    (∀ r z : ℝ, 0 ≤ r → 0 ≤ z → expect1 M ρ Pr B r < ∞ ∧ expect2 M ρ Pr B r z < ∞) ∧
    IsClassicalSol38 M ρ (lRep M ρ Pr B) ∧
    0 < M.ell ρ ∧
    ∀ r z : ℝ, 0 ≤ r → 0 ≤ z →
      lRep M ρ Pr B r z =
        M.C1 ρ * M.beta ^ (-M.p / (1 - M.p)) * Real.exp (M.p / (1 - M.p) * r) +
          M.C2 ρ * M.beta * Real.exp (-r) +
          z * (M.beta * Real.exp (-r) - M.beta / M.ell ρ * Real.exp (-(M.ell ρ * r))) := by
  have hp1 : M.p < 1 := hM.2.2.2.2.2.2.2.2.1
  have hp0 : M.p ≠ 0 := hM.2.2.2.2.2.2.2.2.2
  have hβ : 0 < M.beta := hM.2.2.2.2.2.2.2.1
  have h1p : 0 < 1 - M.p := by linarith
  have hρZ : M.muZ < ρ := by
    have : 0 ≤ M.alpha ^ 2 * |M.p| / (2 * (1 - M.p)) := by positivity
    linarith
  obtain ⟨-, hℓ0, hℓ1⟩ := ell_quadratic_root M hM hZ ρ hρZ
  have hD : 0 < 2 * ρ * (1 - M.p) - M.alpha ^ 2 * M.p := by
    rw [div_lt_iff₀ (by positivity)] at hρp; linarith
  have hZ' : 0 < M.muZ - M.kappa2 := by linarith
  have hf := appendixA_f_closed_form M hM ρ hρ0 hρp Pr B hB
  have hψ := appendixA_psi_closed_form M hM ρ hρ0 hρZ hZ Pr B hB
  -- nonnegativity of the closed forms
  have hfnn : ∀ r : ℝ, 0 ≤ r → 0 ≤ 2 * (1 - M.p) ^ 2 / (2 * ρ * (1 - M.p) - M.alpha ^ 2 * M.p) *
      (Real.exp (M.p / (1 - M.p) * r) + M.p / (1 - M.p) * Real.exp (-r)) := by
    intro r hr
    apply mul_nonneg (by positivity)
    rcases le_or_gt 0 M.p with hp | hp
    · have : 0 ≤ M.p / (1 - M.p) := div_nonneg hp h1p.le
      positivity
    · have hk1 : -1 ≤ M.p / (1 - M.p) := by
        rw [le_div_iff₀ h1p]; linarith
      have hk0 : M.p / (1 - M.p) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hp.le h1p.le
      have hexp : Real.exp (-r) ≤ Real.exp (M.p / (1 - M.p) * r) := by
        apply Real.exp_le_exp.mpr; nlinarith
      nlinarith [Real.exp_pos (-r)]
  have hψnn : ∀ r z : ℝ, 0 ≤ r → 0 ≤ z →
      0 ≤ z * (Real.exp (-(M.ell ρ * r)) / M.ell ρ - Real.exp (-r)) / (M.muZ - M.kappa2) := by
    intro r z hr hz
    apply div_nonneg _ hZ'.le
    apply mul_nonneg hz
    rw [sub_nonneg, le_div_iff₀ hℓ0]
    have h1 : Real.exp (-r) ≤ Real.exp (-(M.ell ρ * r)) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 : 0 < Real.exp (-r) := Real.exp_pos _
    nlinarith
  have hexpl : ∀ r z : ℝ, 0 ≤ r → 0 ≤ z →
      lRep M ρ Pr B r z =
        M.C1 ρ * M.beta ^ (-M.p / (1 - M.p)) * Real.exp (M.p / (1 - M.p) * r) +
          M.C2 ρ * M.beta * Real.exp (-r) +
          z * (M.beta * Real.exp (-r) - M.beta / M.ell ρ * Real.exp (-(M.ell ρ * r))) := by
    intro r z hr hz
    unfold lRep
    rw [hf r hr, hψ r z hr hz, ENNReal.toReal_ofReal (hfnn r hr),
      ENNReal.toReal_ofReal (hψnn r z hr hz)]
    have hrp : M.beta ^ (-1 / (1 - M.p)) * M.beta = M.beta ^ (-M.p / (1 - M.p)) := by
      conv_lhs => rw [show M.beta ^ (-1 / (1 - M.p)) * M.beta =
        M.beta ^ (-1 / (1 - M.p)) * M.beta ^ (1 : ℝ) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hβ]
      congr 1
      field_simp
      ring
    unfold Params.C1 Params.C2
    rw [mul_assoc _ (M.beta ^ (-1 / (1 - M.p))) M.beta, hrp]
    have h1p' := h1p.ne'
    have hZ'' := hZ'.ne'
    have hℓ' := hℓ0.ne'
    generalize hDd : 2 * ρ * (1 - M.p) - M.alpha ^ 2 * M.p = D at hD ⊢
    have hD' := hD.ne'
    field_simp
    ring
  refine ⟨?_, ?_, hℓ0, hexpl⟩
  · intro r z hr hz
    rw [hf r hr, hψ r z hr hz]
    exact ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  · exact sol38_congr M ρ _ _ (fun r z hr hz => (hexpl r z hr hz).symm)
      (eq_3_9_solves_3_8 M hM ρ hρp hρZ hZ)
