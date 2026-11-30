-- Prove2me | solution 1 for BookProof.FockWeightedSchur.dGammaOp_coreRelBound_w
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T11:13:52.35902+00:00
-- url     : https://prove2.me/submissions/a5c08267-6c28-49c8-9d68-b789c89ac84e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

-- Generated from ChapterFockWeightedSchurEsa.lean — solution of BookProof.FockWeightedSchur.dGammaOp_coreRelBound_w
import Mathlib
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
import Theorems.hex_63.hex_82.Thm_BookProof_FockWeightedSchur_normSq_dGamma_le_w
import Theorems.hex_84.hex_08.Thm_BookProof_FockWeightedSchur_diagMax_wSym_eq
import Theorems.hex_1a.hex_54.Thm_BookProof_FockWeightedSchur_normSq_toLp_wgt
import Theorems.hex_02.hex_92.Thm_BookProof_FockSecondQuantization_coe_dGammaOp
import Definitions.hex_02.hex_3e.Def_ChapterCoreBoundsEsa
import Definitions.hex_5a.hex_c8.Def_ChapterFockSchurEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
open BookProof.FockWeightedSchur




open BookProof.FockSecondQuantization BookProof.CoreBounds BookProof.FockSchur
open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
open BookProof.FockSecondQuantization
open BookProof.NavierStokesFlow.IkebeKato

noncomputable section

variable {w : ℕ → ℝ}
variable {col : ℕ → (ℕ →₀ ℂ)} {K B : ℝ}

set_option maxHeartbeats 1000000 in
theorem solution (hw : ∀ k, 1 ≤ w k) (hherm : IsHermCol col)
    (hrow : WRowBound w col K) (hcolg : WColBound w col K) (hK0 : 0 ≤ K) :
    CoreRelBound (wSym w) (dGammaOp col) K := by

  intro x
  set u : FockAlg := fockEquiv.symm x with hu
  rw [coe_dGammaOp col x, diagMax_wSym_eq x]
  have hsq : ‖toLp (dGamma col u)‖ ^ 2 ≤ (K * ‖toLp (wgt w u)‖) ^ 2 := by
    rw [mul_pow, normSq_toLp_wgt]
    exact normSq_dGamma_le_w hw hherm hrow hcolg hK0 u
  have hR : 0 ≤ K * ‖toLp (wgt w u)‖ := mul_nonneg hK0 (norm_nonneg _)
  have hL : 0 ≤ ‖toLp (dGamma col u)‖ := norm_nonneg _
  nlinarith [hsq, hR, hL]
