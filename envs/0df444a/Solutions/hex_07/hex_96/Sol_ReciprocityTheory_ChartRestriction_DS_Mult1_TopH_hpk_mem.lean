-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.hpk_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:07:23.207889+00:00
-- url     : https://prove2.me/submissions/64bb26b8-a793-4890-a982-30ff24d4ccab

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_e4.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HpkMulVecMulVec
import Theorems.hex_7f.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_hpk_sq
import Theorems.hex_02.hex_a9.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_hpk_conjT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution : Hpk k r ∈ GV k r := by
  show (Hpk k r)ᴴ * Hpk k r * Hpk k r = Hpk k r
  rw [hpk_conjT, hpk_sq, Matrix.one_mul]
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
