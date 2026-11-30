-- Prove2me | solution 1 for PI.GalTorsConj.W.ZetaDoubling.dblA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T09:47:46.946331+00:00
-- url     : https://prove2.me/submissions/42e19715-ec44-4e31-8041-6cbf04cd02b0

import Mathlib
import Definitions.hex_be.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_WpBridge
import Definitions.hex_c6.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_AddLaw
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_1c.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_AddDbl
import Theorems.hex_4a.hex_b5.Thm_PI_GalTorsConj_W_ZetaDoubling_hasDerivAt_two_mul
import Theorems.hex_5b.hex_70.Thm_PI_GalTorsConj_W_ZetaDoubling_ev_two
import Theorems.hex_32.hex_c3.Thm_PI_GalTorsConj_W_ZetaDoubling_ev_self
import Theorems.hex_4f.hex_8f.Thm_PI_GalTorsConj_W_ZetaDoubling_derivWeierstrassP_ne_zero
import Theorems.hex_c4.hex_d9.Thm_PI_GalTorsConj_W_ZetaDoubling_hasDerivAt_mu
import Theorems.hex_94.hex_59.Thm_PI_GalTorsConj_W_ZetaDoubling_zetaDbl
import Theorems.hex_12.hex_94.Thm_Formalism_L2_Th1_F_zetaHasDeriv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GalTorsConj PI.GalTorsConj.W
open Formalism.L2.Th1.F
open Filter Topology
open PI.GalTorsConj.W.ZetaDoubling
open OriginCoordinatesAdd
namespace PI.GalTorsConj.W.ZetaDoubling
theorem _root_.solution (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) (h2 : 2 * z ∉ L.lattice) :
    L.weierstrassP (2 * z) = L.weierstrassP z -
      (12 * L.weierstrassP z * L.derivWeierstrassP z * L.derivWeierstrassP z
        - (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) * (6 * L.weierstrassP z ^ 2 - L.g₂ / 2))
        / L.derivWeierstrassP z ^ 2 / 4 := by
  have hy := derivWeierstrassP_ne_zero L hz h2
  have hL := (zetaHasDeriv L (2 * z) h2).comp z (hasDerivAt_two_mul z)
  have hR := ((zetaHasDeriv L z hz).const_mul (2 : ℂ)).add ((hasDerivAt_mu L hz hy).div_const 2)
  have heq : (fun y => 2 * wZeta L y + mu L y / 2) =ᶠ[𝓝 z] (wZeta L ∘ fun y : ℂ => 2 * y) := by
    filter_upwards [ev_self L hz, ev_two L h2] with y h1 h3
    exact (zetaDbl L h1 h3).symm
  have e := (hL.congr_of_eventuallyEq heq).unique hR
  linear_combination (-1 / 2 : ℂ) * e
end PI.GalTorsConj.W.ZetaDoubling
