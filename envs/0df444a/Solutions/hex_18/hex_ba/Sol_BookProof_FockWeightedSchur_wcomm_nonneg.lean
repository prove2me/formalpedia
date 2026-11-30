-- Prove2me | solution 1 for BookProof.FockWeightedSchur.wcomm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T09:54:19.144343+00:00
-- url     : https://prove2.me/submissions/c14b2e37-3905-4d72-8264-77eaaddcda56

-- Generated from ChapterFockWeightedSchurEsa.lean — solution of BookProof.FockWeightedSchur.wcomm_nonneg
import Mathlib
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted
import Theorems.hex_8d.hex_2e.Thm_BookProof_FockWeightedSchur_w_pos
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_02.hex_3e.Def_ChapterCoreBoundsEsa
import Definitions.hex_5a.hex_c8.Def_ChapterFockSchurEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
open BookProof.FockWeightedSchur




open BookProof.FockSecondQuantization BookProof.CoreBounds BookProof.FockSchur
open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.NavierStokesFlow.IkebeKato
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent

noncomputable section

variable {w : ℕ → ℝ}
variable {col : ℕ → (ℕ →₀ ℂ)} {K B : ℝ}

set_option maxHeartbeats 1000000 in
theorem solution (hw : ∀ k, 1 ≤ w k) (hB : WCommBound w col B) : 0 ≤ B :=
  le_trans (Finset.sum_nonneg (s := (col 0).support)
      (f := fun j => ‖(col 0) j‖ * |w j ^ 2 - w 0 ^ 2| / (w 0 * w j)) fun j _ => by
        have : 0 < w 0 * w j := mul_pos (w_pos hw 0) (w_pos hw j)
        positivity) (hB 0)
