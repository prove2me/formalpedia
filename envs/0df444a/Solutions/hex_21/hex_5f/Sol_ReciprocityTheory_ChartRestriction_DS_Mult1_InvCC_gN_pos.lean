-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.gN_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:09:07.192263+00:00
-- url     : https://prove2.me/submissions/fe414980-6714-4d3f-933a-b443b66e170c

import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
import Definitions.hex_ff.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCC
import Theorems.hex_5c.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_norm_le_gN
import Theorems.hex_d5.hex_86.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_isUnit_of_uh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
theorem _root_.solution {g : Mat k r} (hg : g ∈ GV k r) : 0 < gN g := by
  have hne : g ≠ 0 := by
    rintro rfl
    have h := isUnit_of_uh hg
    rw [Matrix.det_zero] at h
    exact not_isUnit_zero h
  exact lt_of_lt_of_le (norm_pos_iff.mpr hne) (norm_le_gN g)
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
