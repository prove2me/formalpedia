-- Prove2me | solution 1 for BookProof.FockWeightedSchur.osc_stone_flow
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T11:27:43.073215+00:00
-- url     : https://prove2.me/submissions/c6bd5cf5-326c-4a52-aca9-84d96705e921
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

-- Generated from ChapterFockWeightedSchurEsa.lean — solution of BookProof.FockWeightedSchur.osc_stone_flow
import Mathlib
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
import Theorems.hex_a8.hex_7d.Thm_BookProof_FockWeightedSchur_dGamma_stone_flow_w
import Theorems.hex_c8.hex_3d.Thm_BookProof_FockWeightedSchur_oscW_ge_one
import Theorems.hex_e2.hex_b8.Thm_BookProof_FockWeightedSchur_isHermCol_oscCol
import Theorems.hex_8c.hex_01.Thm_BookProof_FockWeightedSchur_wRow_oscCol
import Theorems.hex_81.hex_ab.Thm_BookProof_FockWeightedSchur_wCol_oscCol
import Theorems.hex_b8.hex_33.Thm_BookProof_FockWeightedSchur_wComm_oscCol
import Definitions.hex_02.hex_3e.Def_ChapterCoreBoundsEsa
import Definitions.hex_5a.hex_c8.Def_ChapterFockSchurEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
open BookProof.FockWeightedSchur




open BookProof.FockSecondQuantization BookProof.CoreBounds BookProof.FockSchur
open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
open BookProof.EsaClosure
open BookProof.FockSecondQuantization
open BookProof.StoneBridge

noncomputable section

variable {w : ℕ → ℝ}
variable {col : ℕ → (ℕ →₀ ℂ)} {K B : ℝ}

set_option maxHeartbeats 1000000 in
theorem solution :
    ∃ (T : UnboundedSelfAdjoint Fock) (U : ℝ → (Fock →L[ℂ] Fock)),
      IsSelfAdjointExtension (dGammaOp oscCol) T.op ∧ IsStoneFlow T U :=
  dGamma_stone_flow_w (w := oscW) (K := 2) (B := 4) oscW_ge_one isHermCol_oscCol
      wRow_oscCol wCol_oscCol (by norm_num) wComm_oscCol
