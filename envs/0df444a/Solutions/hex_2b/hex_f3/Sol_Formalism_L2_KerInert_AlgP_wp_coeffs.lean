-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.wp_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:59:30.411813+00:00
-- url     : https://prove2.me/submissions/38c784c1-2c41-4866-9097-2ccb5fa6dd11

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Theorems.hex_42.hex_46.Thm_Formalism_L2_KerInert_AlgP_ev_add_notMem
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_93.hex_53.Thm_Formalism_FG_InjVAux_HasOrd_mono
import Theorems.hex_a0.hex_0c.Thm_Formalism_FG_InvIntVAux_Low_mono
import Theorems.hex_8c.hex_c7.Thm_Formalism_G_LogCR_Agree_mono
import Theorems.hex_27.hex_4b.Thm_Formalism_L2_KerInert_AlgP_coeff0_taylor0
import Theorems.hex_76.hex_75.Thm_Formalism_L2_KerInert_AlgP_coeff1_taylor0
import Theorems.hex_42.hex_00.Thm_Formalism_L2_Th1_E_AddThm_hasDerivAt_P
import Theorems.hex_a8.hex_86.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_hasDerivAt_P
import Theorems.hex_9a.hex_3d.Thm_Formalism_L2_Th1_F_PDeriv_hasDerivAt_P
import Theorems.hex_f7.hex_92.Thm_Formalism_L2_Th1_F_Taylor_coeff_taylor0
import Theorems.hex_d9.hex_86.Thm_Formalism_L2_Th1_F_pSecond
import Theorems.hex_64.hex_3f.Thm_Formalism_LT_CoeffP_Bd_mono
import Theorems.hex_28.hex_bc.Thm_Formalism_LT_InvIntP_Low_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
open Formalism.L2.Th1.F
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (L : PeriodPair) {P : ℂ} (hP : P ∉ L.lattice) :
    PowerSeries.coeff 0 (taylor0 (fun z => L.weierstrassP (z + P))) = L.weierstrassP P ∧
    PowerSeries.coeff 1 (taylor0 (fun z => L.weierstrassP (z + P))) = L.derivWeierstrassP P ∧
    PowerSeries.coeff 2 (taylor0 (fun z => L.weierstrassP (z + P))) =
      (6 * L.weierstrassP P ^ 2 - L.g₂ / 2) / 2 := by
  have hev := ev_add_notMem L hP
  have hW : ∀ z, z + P ∉ L.lattice → HasDerivAt (fun z => L.weierstrassP (z + P)) (L.derivWeierstrassP (z + P)) z :=
    fun z hz => (PDeriv.hasDerivAt_P L hz).comp_add_const z P
  have hP0 : (0 : ℂ) + P ∉ L.lattice := by rwa [zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff0_taylor0, zero_add]
  · rw [coeff1_taylor0, (hW 0 hP0).deriv, zero_add]
  · rw [Taylor.coeff_taylor0, iteratedDeriv_succ, iteratedDeriv_one]
    have hd : deriv (fun z => L.weierstrassP (z + P)) =ᶠ[𝓝 (0 : ℂ)] fun z => L.derivWeierstrassP (z + P) :=
      hev.mono fun z hz => (hW z hz).deriv
    rw [Filter.EventuallyEq.deriv_eq hd, ((pSecond L (0 + P) hP0).comp_add_const 0 P).deriv, zero_add]
    norm_num
end Formalism.L2.KerInert.AlgP
