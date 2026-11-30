-- Prove2me | solution 1 for GlobalTheory.LoopC.RowSplit.StarStable.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:24:05.371182+00:00
-- url     : https://prove2.me/submissions/ced7ddfc-b0d4-405f-b725-7b8b3e04293e

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameFixingIsometrySplitRowLattice
import Theorems.hex_f6.hex_bd.Thm_GlobalTheory_LoopC_RowSplit_star_int
import Theorems.hex_1c.hex_b3.Thm_GlobalTheory_LoopC_RowSplit_mem_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowSplit
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
namespace GlobalTheory.LoopC.RowSplit
namespace StarStable
theorem _root_.solution {I : FI E} (hI : StarStable I) (h0 : I ≠ 0) : StarStable I⁻¹ := by
  intro x hx
  rw [mem_inv h0] at hx ⊢
  intro y hy
  have := star_int (hx _ (hI y hy))
  rwa [star_mul, star_star, mul_comm] at this
end StarStable
end GlobalTheory.LoopC.RowSplit
