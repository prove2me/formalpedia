-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.WeierstrassODE.ode_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:50:11.513037+00:00
-- url     : https://prove2.me/submissions/b4684334-0d25-4159-b916-29c73ef42a36

import Definitions.hex_1f.hex_57.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_UniqInvOfLat
import Definitions.hex_8f.hex_24.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_WeierstrassPEventuallyEq
import Theorems.hex_c2.hex_36.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_WeierstrassODE_wp_eq
import Theorems.hex_92.hex_33.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_WeierstrassODE_dwp_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5 Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.WeierstrassODE
open Filter Topology
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.WeierstrassODE
theorem _root_.solution (L : PeriodPair) (z : ℂ) (hz : z ∉ L.lattice) (hz0 : z ≠ 0) :
    (z ^ 3 * L.derivWeierstrassPExcept 0 z - 2) ^ 2 =
      4 * (z ^ 2 * L.weierstrassPExcept 0 z + 1) ^ 3
        - L.g₂ * (z ^ 6 * L.weierstrassPExcept 0 z + z ^ 4) - L.g₃ * z ^ 6 := by
  have e := L.derivWeierstrassP_sq z hz
  rw [wp_eq, dwp_eq] at e
  set f := L.weierstrassPExcept 0 z
  set f' := L.derivWeierstrassPExcept 0 z
  have key : (z ^ 3 * f' - 2) ^ 2 - (4 * (z ^ 2 * f + 1) ^ 3
        - L.g₂ * (z ^ 6 * f + z ^ 4) - L.g₃ * z ^ 6) =
      z ^ 6 * ((f' - 2 / z ^ 3) ^ 2 - (4 * (f + 1 / z ^ 2) ^ 3 - L.g₂ * (f + 1 / z ^ 2) - L.g₃)) := by
    field_simp
  rw [e, sub_self, mul_zero] at key
  exact sub_eq_zero.mp key
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.WeierstrassODE
