-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.norm_one_of_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:55:12.237011+00:00
-- url     : https://prove2.me/submissions/b57636a7-002d-4d5e-b8b0-fc9ffc86b0a6

import Mathlib
import Definitions.hex_2d.hex_bc.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorBasic
import Definitions.hex_50.hex_76.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorHensel
import Definitions.hex_24.hex_0a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorSub
import Definitions.hex_be.hex_af.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM Formalism.ELL WeierstrassCurve
open Formalism.L2.Th1.E (px py IntCurve)
open Formalism.L2.Th1.A (shortW)
variable {l : ℕ} [Fact l.Prime] {g2 g3 : ℂ_[l]}
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution {C : Type} [NormedField C] [IsUltrametricDist C] {c d : C} (hd : ‖d‖ = 1)
    (h : ‖c - d‖ < 1) : ‖c‖ = 1 := by
  have hne : ‖d‖ ≠ ‖c - d‖ := by rw [hd]; exact (ne_of_lt h).symm
  have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
  rw [add_sub_cancel, hd] at h2
  rw [h2]
  exact max_eq_left h.le
end ReciprocityTheory.ChartRestriction.L1
