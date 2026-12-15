-- Prove2me | solution 1 for BlockchainNV.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T19:15:54.773737+00:00
-- url     : https://prove2.me/submissions/2c82b442-53b9-44e4-a7fd-29120af72275

import Mathlib
import Definitions.hex_7c.hex_7a.Def_BlockchainNV_Params
import Definitions.hex_55.hex_f3.Def_BlockchainNV_IsModel
import Definitions.hex_58.hex_d0.Def_BlockchainNV_PiStar
import Definitions.hex_9c.hex_99.Def_BlockchainNV_PiStarO
import Theorems.hex_94.hex_7d.Thm_BlockchainNV_blockchain_expected_profit
import Theorems.hex_21.hex_61.Thm_BlockchainNV_traditional_optimal_profit

open MeasureTheory ProbabilityTheory BlockchainNV

theorem solution (θ : Params) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ε : Ω → ℝ} (hM : IsModel θ P X ε) (z : ℝ)
    (hz : cdf (gaussianReal 0 1) z = (θ.p - θ.w) / (θ.p - θ.s)) :
    let σD : ℝ := Real.sqrt (θ.beta ^ 2 * θ.sigmaX ^ 2 + θ.sigma ^ 2)
    ∫ ω, PiStar θ P ε (X ω) ∂P =
        (θ.p - θ.w) * (θ.lam + θ.beta * θ.muX) - (θ.p - θ.s) * θ.sigma * gaussianPDFReal 0 1 z ∧
      PiStarO θ P X ε =
        (θ.p - θ.w) * (θ.lam + θ.beta * θ.muX) - (θ.p - θ.s) * σD * gaussianPDFReal 0 1 z ∧
      (∫ ω, PiStar θ P ε (X ω) ∂P) - PiStarO θ P X ε =
        (θ.p - θ.s) * (σD - θ.sigma) * gaussianPDFReal 0 1 z ∧
      0 < (θ.p - θ.s) * (σD - θ.sigma) * gaussianPDFReal 0 1 z := by
  intro σD
  have h1 : ∫ ω, PiStar θ P ε (X ω) ∂P =
      (θ.p - θ.w) * (θ.lam + θ.beta * θ.muX) -
        (θ.p - θ.s) * θ.sigma * gaussianPDFReal 0 1 z :=
    BlockchainNV.blockchain_expected_profit θ hM z hz
  have h2 : PiStarO θ P X ε =
      (θ.p - θ.w) * (θ.lam + θ.beta * θ.muX) -
        (θ.p - θ.s) * σD * gaussianPDFReal 0 1 z :=
    (BlockchainNV.traditional_optimal_profit θ hM z hz).2
  have h3 : (∫ ω, PiStar θ P ε (X ω) ∂P) - PiStarO θ P X ε =
      (θ.p - θ.s) * (σD - θ.sigma) * gaussianPDFReal 0 1 z := by
    rw [h1, h2]
    ring
  have hps : 0 < θ.p - θ.s := by linarith [θ.s_lt_w, θ.w_lt_p]
  have hσ : θ.sigma < σD := by
    have hsq : θ.sigma ^ 2 < θ.beta ^ 2 * θ.sigmaX ^ 2 + θ.sigma ^ 2 := by
      have hpos : 0 < θ.beta ^ 2 * θ.sigmaX ^ 2 :=
        mul_pos (sq_pos_of_pos θ.beta_pos) (sq_pos_of_pos θ.sigmaX_pos)
      linarith
    calc
      θ.sigma = Real.sqrt (θ.sigma ^ 2) := (Real.sqrt_sq θ.sigma_pos.le).symm
      _ < σD := Real.sqrt_lt_sqrt (sq_nonneg θ.sigma) hsq
  have hφ : 0 < gaussianPDFReal 0 1 z := gaussianPDFReal_pos 0 1 z one_ne_zero
  have h4 : 0 < (θ.p - θ.s) * (σD - θ.sigma) * gaussianPDFReal 0 1 z :=
    mul_pos (mul_pos hps (sub_pos.mpr hσ)) hφ
  exact ⟨h1, h2, h3, h4⟩
