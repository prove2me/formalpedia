-- Prove2me | solution 1 for BookProof.GradedBandSchur.dGamma_essentiallySelfAdjointOn_core_gradedBand
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T16:48:36.158023+00:00
-- url     : https://prove2.me/submissions/b39a6647-2aca-42a4-bcd7-54739d1667ed
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

-- Generated from ChapterGradedBandSchurEsa.lean — solution of BookProof.GradedBandSchur.dGamma_essentiallySelfAdjointOn_core_gradedBand
import Mathlib
import Definitions.hex_cd.hex_93.Def_ChapterGradedBandSchurEsaPromoted
import Theorems.hex_82.hex_61.Thm_BookProof_GradedBandSchur_degW_ge_one
import Theorems.hex_2b.hex_45.Thm_BookProof_GradedBandSchur_wRow_of_gradedBand
import Theorems.hex_83.hex_f9.Thm_BookProof_GradedBandSchur_wCol_of_gradedBand
import Theorems.hex_96.hex_0d.Thm_BookProof_GradedBandSchur_wComm_of_gradedBand
import Theorems.hex_11.hex_c7.Thm_BookProof_FockWeightedSchur_dGamma_essentiallySelfAdjointOn_core_w
import Definitions.hex_5a.hex_c8.Def_ChapterFockSchurEsa
import Definitions.hex_5a.hex_fc.Def_ChapterFockWeightedSchurEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
open BookProof.GradedBandSchur




open BookProof.FockSecondQuantization BookProof.FockSchur BookProof.FockWeightedSchur
open BookProof.FarisLavine BookProof.NavierStokesFlow
open BookProof.FockSecondQuantization

noncomputable section

variable {col : ℕ → (ℕ →₀ ℂ)} {deg : ℕ → ℕ} {D M : ℕ} {C : ℝ}

variable {col : ℕ → (ℕ →₀ ℂ)} {deg : ℕ → ℕ} {D M : ℕ} {C : ℝ}

set_option maxHeartbeats 1000000 in
theorem solution (hC : 0 ≤ C) (hherm : IsHermCol col)
    (hcard : ∀ k, (col k).support.card ≤ M)
    (hband : ∀ k, ∀ j ∈ (col k).support, ((deg j : ℤ) - (deg k : ℤ)).natAbs ≤ D)
    (hent : ∀ k j, ‖(col k) j‖ ≤ C * ((deg k : ℝ) + 1)) :
    EssentiallySelfAdjointOn (lpFiniteModes Conf) (dGammaOp col) :=
  dGamma_essentiallySelfAdjointOn_core_w (degW_ge_one deg) hherm
      (wRow_of_gradedBand hC hcard hent) (wCol_of_gradedBand hC hherm hcard hent)
      (mul_nonneg hC (by positivity)) (wComm_of_gradedBand hC hcard hband hent)
