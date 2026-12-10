-- Prove2me | solution 1 for GlobalTheory.T.level_induction_from_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T10:18:34.001481+00:00
-- url     : https://prove2.me/submissions/bc569559-056e-43ac-8245-5509a6eec2c5

import Mathlib
import Definitions.hex_44.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelInductionFromPairs
import Definitions.hex_d8.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ParRowZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_b2.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelInductionFromPairsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_df.hex_4a.Thm_GlobalTheory_RowArrow_rowStep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → PairEx → RowModels → RowStep := by
  first | exact @GlobalTheory.RowArrow.rowStep | exact GlobalTheory.RowArrow.rowStep | (intros; apply GlobalTheory.RowArrow.rowStep <;> assumption)
end _root_.GlobalTheory.T
