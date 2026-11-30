-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.UnitB.ex_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:42:19.204292+00:00
-- url     : https://prove2.me/submissions/3c8f46f3-fcfc-4e90-a2a8-a7c50851d002

import Definitions.hex_5b.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeB
import Definitions.hex_06.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeC
import Theorems.hex_25.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_umat_mul
import Theorems.hex_b3.hex_e2.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_umat_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UnitB
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.UnitB
theorem _root_.solution {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) (s t : ℝ) :
    ex X hX (s + t) = ex X hX s * ex X hX t := by
  apply Subtype.ext
  apply Units.ext
  show Formalism.MainNotions.S.umat (ex X hX (s + t)) = Formalism.MainNotions.S.umat (ex X hX s * ex X hX t)
  rw [umat_mul, umat_ex, umat_ex, umat_ex, Complex.ofReal_add, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left _).smul_right _)
end ReciprocityTheory.ChartRestriction.DS.UnitB
