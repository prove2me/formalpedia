-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KLI.mobius_mul_base_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:44:04.376483+00:00
-- url     : https://prove2.me/submissions/bee015e0-c167-4079-aa70-c36aa22d8b39

import Definitions.hex_d8.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_UnitDetOfUnitary
import Definitions.hex_77.hex_45.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_IsUnitDenominatorBasePoint
import Theorems.hex_37.hex_15.Thm_PositivityTheory_SiegelWeilFormula_KLI_isUnit_denominator_base_point
import Theorems.hex_70.hex_3f.Thm_PositivityTheory_SiegelWeilFormula_KLI_mR_mul
import Theorems.hex_83.hex_f4.Thm_PositivityTheory_SiegelWeilFormula_KLI_mob_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
open Complex
namespace PositivityTheory.SiegelWeilFormula.KLI
theorem _root_.solution (sg : ℤˣ) (g h : GR n) : mob (mR (g * h)) (Z0 sg) = mob (mR g) (mob (mR h) (Z0 sg)) := by
  rw [mR_mul]; exact mob_mul _ _ _ (isUnit_denominator_base_point sg h)
end PositivityTheory.SiegelWeilFormula.KLI
