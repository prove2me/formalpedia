-- Prove2me | solution 1 for RMT.operatorNorm_one_eq_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T13:42:34.714928+00:00
-- url     : https://prove2.me/submissions/f324f931-d54e-458e-ae4d-48d2d321a16c

import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.CStarAlgebra.Matrix


theorem _root_.solution {n : ℕ} (hn : 0 < n) :
    HansonWright.operatorNorm (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [HansonWright.operatorNorm, map_one]
  exact ContinuousLinearMap.norm_id

