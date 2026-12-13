-- Prove2me | Definitions.hex_b6.hex_a9.Def_VSubmissionRecordFixedParameters
-- name    : VSubmissionRecordFixedParameters
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:24:48.556884+00:00
-- url     : https://prove2.me/theorems/b6a99671-373b-519c-b0ce-be68957a1158
-- title:
--   Van der Waerden module Submission.Record.FixedParameters
-- statement:
--   Module `Submission.Record.FixedParameters` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_b3.hex_d7.Def_VSubmissionRecordParameters
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

/-- A cofinal family suffices by monotonicity. Rationality is convenient for the
rank certificates, which use exact division before rounding their thresholds. -/
class FixedCoeff where
  e : ℚ
  pos : 0 < e
  small : e < 1 / 1000000000000

variable [cfg : FixedCoeff]

def fcCq : ℚ := 1/8 - 2*cfg.e
def fcBq : ℚ := 1/2 - 2*cfg.e
def fcGq : ℚ := 1/2 - 4*cfg.e
def fcMuQ : ℚ := (fcGq * fcBq - 2*fcCq)/2

noncomputable section

def fcE : ℝ := cfg.e
def fcC : ℝ := fcCq
def fcB : ℝ := fcBq
def fcG : ℝ := fcGq
def fcA : ℝ := 1/2 - fcE
def fcMu : ℝ := fcMuQ
def fcLoss : ℝ := fcE/1000

theorem fcEpos : 0 < fcE := Rat.cast_pos.mpr cfg.pos
theorem fcEsmall : fcE < 1/1000000000000 := by
  have h := Rat.cast_lt (K := ℝ) |>.mpr cfg.small
  simpa [fcE] using h

theorem fcCe : fcC = 1/8 - 2*fcE := by simp [fcC, fcCq, fcE]
theorem fcBe : fcB = 1/2 - 2*fcE := by simp [fcB, fcBq, fcE]
theorem fcGe : fcG = 1/2 - 4*fcE := by simp [fcG, fcGq, fcE]
theorem fcMu_eq : fcMu = (fcG * fcB - 2*fcC)/2 := by
  simp [fcMu, fcMuQ, fcG, fcB, fcC]
theorem fcMu_e : fcMu = fcE/2 + 4*fcE^2 := by rw [fcMu_eq, fcGe, fcBe, fcCe]; ring



theorem fcApos : 0 < fcA := by unfold fcA; linarith [fcEsmall]
theorem fcAlt : fcA < 1/2 := by unfold fcA; linarith [fcEpos]
theorem fcCpos : 0 < fcC := by linarith [fcCe, fcEsmall]
theorem fcClt : fcC < 1/8 := by linarith [fcCe, fcEpos]
theorem fcBpos : 0 < fcB := by linarith [fcBe, fcEsmall]
theorem fcBlt : fcB < fcA := by unfold fcA; linarith [fcBe, fcEpos]
theorem fcGpos : 0 < fcG := by linarith [fcGe, fcEsmall]
theorem fcGlt : fcG < 1/2 := by linarith [fcGe, fcEpos]
theorem fcLoss_pos : 0 < fcLoss := div_pos fcEpos (by norm_num)
theorem fcLoss_lt : fcLoss < fcB := by unfold fcLoss; linarith [fcEsmall, fcBe]
theorem fcMu_pos : 0 < fcMu := by nlinarith [fcMu_e, fcEpos, sq_nonneg fcE]
theorem fcBqpos : 0 < fcBq := Rat.cast_pos (K := ℝ) |>.mp fcBpos
theorem fcCqpos : 0 < fcCq := Rat.cast_pos (K := ℝ) |>.mp fcCpos
theorem fcMuQpos : 0 < fcMuQ := Rat.cast_pos (K := ℝ) |>.mp fcMu_pos
theorem fcMargin : 2 * fcCq < fcGq * fcBq := by
  have h := fcMuQpos
  unfold fcMuQ at h
  linarith

/-- Both branches retain a uniform positive budget after the prime, dimension
and factor-two Bernoulli losses. -/
theorem fc_rank_gap {τ η : ℝ} (ht : τ ≤ fcG) (hn : 0 ≤ η) (hu : η ≤ 2)
    (hm : fcB * τ - η * fcC = fcMu) :
    30 * fcLoss ≤ τ * (fcB - fcLoss) - (1 + fcLoss) * (fcC + fcLoss) * η := by
  have hp := fcLoss_pos
  have hl : fcLoss < 1 := by unfold fcLoss; linarith [fcEsmall]
  have hcost : (1 + fcLoss) * (fcC + fcLoss) ≤ fcC + 3 * fcLoss := by
    nlinarith [mul_le_mul_of_nonneg_right fcClt.le hp.le]
  have hμ : 500 * fcLoss ≤ fcMu := by
    unfold fcLoss
    nlinarith [fcMu_e, sq_nonneg fcE]
  linarith [mul_le_mul_of_nonneg_right hcost hn,
    mul_le_mul_of_nonneg_left hu hp.le,
    mul_le_mul_of_nonneg_right (ht.trans fcGlt.le) hp.le]

theorem fc_volume_gap : 2 * (1 + fcLoss) * (fcC + fcLoss) < fcG * (fcB - fcLoss) := by
  have hp := fcLoss_pos
  have hl : fcLoss < 1 := by unfold fcLoss; linarith [fcEsmall]
  have hcost : (1 + fcLoss) * (fcC + fcLoss) ≤ fcC + 3 * fcLoss := by
    nlinarith [mul_le_mul_of_nonneg_right fcClt.le hp.le]
  have hμ : 500 * fcLoss ≤ fcMu := by
    unfold fcLoss
    nlinarith [fcMu_e, sq_nonneg fcE]
  linarith [fcMu_eq, mul_le_mul_of_nonneg_right fcGlt.le hp.le]

theorem fixed_rich_rank_margin {D R : ℕ} (hD : 0 < D) (hR : R ≤ D) :
    let κ : ℚ := (R : ℚ) / (D : ℚ)
    let ν : ℚ := 2 - κ
    let θ : ℚ := (κ * fcCq + fcGq * fcBq - ν * fcCq) / (2 * fcBq)
    0 < fcMuQ ∧ 0 < θ ∧ θ < fcGq ∧ fcBq * θ - κ * fcCq = fcMuQ ∧
      fcBq * (fcGq - θ) - ν * fcCq = fcMuQ ∧ fcMuQ = fcMuQ := by
  have hd : (0 : ℚ) < D := by exact_mod_cast hD
  obtain ⟨h, l, u, p, q⟩ := rank_split_margin fcBq fcGq fcCq ((R : ℚ) / D)
    fcBqpos fcCqpos fcMargin (by positivity) ((div_le_one hd).mpr (by exact_mod_cast hR))
  exact ⟨h,l,u,p,q,rfl⟩

end
end OAI.QuantitativeVanDerWaerden


