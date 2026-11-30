-- Prove2me | solution 1 for P2M_GlobalTheory_T_offDiagonalRamified_bound_along_family__9370bc4cfa0c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:01:58.052136+00:00
-- url     : https://prove2.me/submissions/b439b1df-2ceb-4f17-9325-c899592c6a61

import Mathlib
import Definitions.hex_20.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagonalRamifiedBoundAlongFamily
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_27.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagonalRamifiedBoundAlongFamilyStatement
import Theorems.hex_68.hex_c3.Thm_GlobalTheory_RamifiedOffD_offDiagonalRamified_bound_along_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {eps : ℝ} (Fm : FamP eps), 0 < eps → eps < 1 / 52 → ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x, x0 ≤ x → ∀ hx : Fm.x1 < x, ∀ i : Fm.Ix x, Formalism.MainNotions.WeightDegreeSizes.DiscriminantOffsetBound (Fm.D x i) (Fm.L x i) C := by
  first | exact @GlobalTheory.RamifiedOffD.offDiagonalRamified_bound_along_family | exact GlobalTheory.RamifiedOffD.offDiagonalRamified_bound_along_family | (intros; apply GlobalTheory.RamifiedOffD.offDiagonalRamified_bound_along_family <;> assumption)
end _root_.GlobalTheory.T
