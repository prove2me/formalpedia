-- Prove2me | solution 1 for Formalism.L2.Th1.E.AnaSysW.transW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:51:30.895178+00:00
-- url     : https://prove2.me/submissions/fab64b6f-576a-4045-bd66-275b2aadbad0

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_51.hex_c9.Thm_Formalism_L2_Th1_E_AnaSysW_lgS
import Theorems.hex_a1.hex_a4.Thm_Formalism_L2_Th1_E_AnaSysW_ptW_notMem
import Theorems.hex_be.hex_f8.Thm_Formalism_L2_Th1_E_AnaSysW_lattice_model_map
import Theorems.hex_c1.hex_4f.Thm_Formalism_L2_Th1_E_AnaSysW_lattice_model_g2
import Theorems.hex_6c.hex_2b.Thm_Formalism_L2_Th1_E_AnaSysW_lattice_model_g3
import Theorems.hex_0e.hex_2b.Thm_Formalism_L2_Th1_E_AnaSysW_transC
import Theorems.hex_d1.hex_81.Thm_Formalism_L2_Th1_E_AnaSysW_map_analytic_x_at_zero
import Theorems.hex_88.hex_26.Thm_Formalism_L2_Th1_E_AnaSysW_map_analytic_y_at_zero
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_16.hex_0b.Thm_Formalism_L2_Th1_A_expSpec
import Theorems.hex_99.hex_1d.Thm_Formalism_L2_Th1_A_plusMap
import Theorems.hex_12.hex_6c.Thm_Formalism_L2_Th1_A_zMap
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_38.hex_6f.Thm_Formalism_L2_Th1_D_expSpec
import Theorems.hex_e9.hex_23.Thm_Formalism_L2_Th1_E_AnaSys_lgS
import Theorems.hex_63.hex_d8.Thm_Formalism_L2_Th1_E_AnaSys_transC
import Theorems.hex_72.hex_7a.Thm_P2M_Formalism_L2_Th1_B_Map_map_psubst__d587dd5fe1df
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.AnaSysW
open Formalism.L2.Th1
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l ι W}
variable (l ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
namespace Formalism.L2.Th1.E.AnaSysW
theorem _root_.solution (hU : Unif l L ι W) (t : ℂ) (ht : t ∉ L.lattice) :
    inW l ι W (xf L (W0 l ι W) t) = xT W (ptW l L ι W t) := by
  have hz := A.zMap ℂ ℂ_[l] (ι : ℂ →+* ℂ_[l]) (W0 l ι W)
  have hp := (A.plusMap ℂ ℂ_[l] (ι : ℂ →+* ℂ_[l]) (W0 l ι W) (xf L (W0 l ι W) t 0)
    (yf L (W0 l ι W) t 0)).2.1
  have he := A.expSpec ℂ_[l] W
  unfold inW
  rw [← transC t (lattice_model_g2 hU) (lattice_model_g3 hU) ht, B.Map.map_psubst' _ (A.expSpec ℂ _).1, hz.2.1, hp, lattice_model_map,
    subst_comp_subst_apply (B.Ph.hs he.1) (lgS l W), he.2.2.2.1, X_subst, ptW_notMem hU t ht]
  simp only [xT, px, py, RingEquiv.coe_toRingHom, map_analytic_x_at_zero, map_analytic_y_at_zero]
end Formalism.L2.Th1.E.AnaSysW
