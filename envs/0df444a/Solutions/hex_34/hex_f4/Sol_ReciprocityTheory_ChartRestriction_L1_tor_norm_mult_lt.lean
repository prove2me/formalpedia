-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.tor_norm_mult_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:40:56.671986+00:00
-- url     : https://prove2.me/submissions/85f77d40-9eb0-45fa-9597-91c159337f74

import Mathlib
import Definitions.hex_39.hex_ff.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorTwo
import Definitions.hex_be.hex_af.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorLift
import Definitions.hex_33.hex_f3.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorContr
import Definitions.hex_8d.hex_a9.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorClose
import Definitions.hex_6b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorMain
import Theorems.hex_9f.hex_96.Thm_ReciprocityTheory_ChartRestriction_L1_norm_l_Cl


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
theorem _root_.solution (N : ℕ) (hN0 : 0 < N) : ‖((l ^ N.totient : ℕ) : ℂ_[l])‖ < 1 := by
  have hl : ‖(l : ℂ_[l])‖ < 1 := by
    rw [norm_l_Cl]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
  rw [Nat.cast_pow, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hl (Nat.totient_pos.mpr hN0).ne'
end ReciprocityTheory.ChartRestriction.L1
