-- Prove2me | solution 1 for GlobalTheory.FormalLog.om_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T18:54:30.597919+00:00
-- url     : https://prove2.me/submissions/a75e0a78-f888-4cd9-8b80-87310a7b70a8

import Mathlib
import Definitions.hex_ee.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalEvSecondPointOfXZero
import Definitions.hex_0d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalFamilyConstantCoeffZeroZeroSecondVar
import Theorems.hex_c4.hex_5d.Thm_GlobalTheory_FormalLog_om_Q
import Theorems.hex_ae.hex_77.Thm_GlobalTheory_FormalLog_czX
import Theorems.hex_a6.hex_bf.Thm_GlobalTheory_FormalLog_om_P
import Theorems.hex_cc.hex_4c.Thm_GlobalTheory_FormalLog_d_evF
import Theorems.hex_8b.hex_f4.Thm_GlobalTheory_FormalLog_ez_F
import Theorems.hex_47.hex_55.Thm_GlobalTheory_FormalLog_ez_dx
import Theorems.hex_49.hex_00.Thm_GlobalTheory_FormalLog_ez_dy
import Theorems.hex_26.hex_d5.Thm_GlobalTheory_FormalCalc_pderiv_comm
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_69.hex_bb.Thm_GlobalTheory_FormalLog_cz1
import Theorems.hex_46.hex_a0.Thm_GlobalTheory_FormalLog_czY
import Theorems.hex_e8.hex_4f.Thm_GlobalTheory_FormalLog_ev_add
import Theorems.hex_96.hex_7f.Thm_GlobalTheory_FormalLog_ev_mul
import Theorems.hex_50.hex_f7.Thm_GlobalTheory_FormalLog_ev_sum
import Theorems.hex_82.hex_61.Thm_GlobalTheory_FormalLog_pderiv_comm
import Theorems.hex_23.hex_b0.Thm_GlobalTheory_FormalLog_pderiv_ev_zero
import Theorems.hex_d3.hex_86.Thm_GlobalTheory_FormalLog_pderiv_pt
import Theorems.hex_52.hex_fb.Thm_P2M_GlobalTheory_FormalLog_ev_zero__96b7e70e62c8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.FormalLog
variable {k : Type} [CommRing k] {d : ℕ}
variable (G : FGLaw k d)
namespace GlobalTheory.FormalLog
theorem _root_.solution (i a b : Fin d) :
    ∑ j, Jac G j b * pderiv k ((0 : Fin 1), a) (Om G i j) = ∑ c, pderiv k ((0 : Fin 1), c) (Om G i a) * Jac G c b := by
  have hQ := congrArg (fun g => ev (n := 1) ![pt k d 0, 0] (pderiv k ((0 : Fin 2), a) g)) (om_Q G i b)
  have hP := congrArg (fun g => ev (n := 1) ![pt k d 0, 0] (pderiv k ((1 : Fin 2), b) g)) (om_P G i a)
  beta_reduce at hQ hP
  rw [pderiv_ev_zero czY _ _ (fun j l => by fin_cases j; simp [pderiv_pt]), ev_zero' cz1] at hQ
  rw [pderiv_ev_zero czX _ _ (fun j l => by fin_cases j; simp [pderiv_pt]), ev_zero' cz1] at hP
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, d_evF, ev_sum cz1, ev_add cz1, ev_mul cz1, ez_F, ez_dx,
    ez_dy, Ar, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hQ hP
  rw [Finset.sum_add_distrib] at hQ hP
  have hR : ∑ j, Om G i j * ev (n := 1) ![pt k d 0, 0] (pderiv k ((0 : Fin 2), a) (pderiv k ((1 : Fin 2), b) (G.F j))) =
      ∑ j, Om G i j * ev (n := 1) ![pt k d 0, 0] (pderiv k ((1 : Fin 2), b) (pderiv k ((0 : Fin 2), a) (G.F j))) := by
    simp only [pderiv_comm ((0 : Fin 2), a) ((1 : Fin 2), b)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_mul, one_mul, zero_mul] at hQ hP
  rw [hR] at hQ
  linear_combination hQ - hP
end GlobalTheory.FormalLog
