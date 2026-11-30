-- Prove2me | solution 1 for GlobalTheory.LoopV.Cell.strLo_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:45:58.78541+00:00
-- url     : https://prove2.me/submissions/d4d4c4ff-9a3d-4fc6-a4ed-d980b3476b14

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Theorems.hex_d8.hex_c6.Thm_GlobalTheory_LoopV_Cell_strLo_mul
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_LoopV_Cell_lo_tri
import Theorems.hex_46.hex_03.Thm_GlobalTheory_LoopV_Cell_lo_det
import Theorems.hex_84.hex_bd.Thm_GlobalTheory_LoopV_Cell_conj_cancel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LoopV.Cell
theorem _root_.solution {L : Matrix (Fin N) (Fin N) K} (h : IsLoUni L) (x : Matrix (Fin N) (Fin N) K) :
    StrLo (L * x * L⁻¹) ↔ StrLo x := by
  have hL := lo_tri h
  have hd := lo_det h
  have := Matrix.invertibleOfIsUnitDet L hd
  have hLi : L⁻¹.BlockTriangular OrderDual.toDual := Matrix.blockTriangular_inv_of_blockTriangular hL
  constructor
  · intro hx
    have := strLo_mul hLi hL hx
    rwa [conj_cancel hd] at this
  · intro hx
    exact strLo_mul hL hLi hx
end GlobalTheory.LoopV.Cell
