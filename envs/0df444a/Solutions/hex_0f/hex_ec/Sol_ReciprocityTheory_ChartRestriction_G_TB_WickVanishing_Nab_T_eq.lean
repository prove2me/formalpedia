-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab.T_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:11:52.502153+00:00
-- url     : https://prove2.me/submissions/df5af2ce-f422-4e5d-a1b9-306e2af9068f

import Definitions.hex_eb.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ConnectionKillsSeries
import Definitions.hex_e5.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeBilinearTermEqNegDoubleSum
import Definitions.hex_12.hex_d1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogInv
import Definitions.hex_56.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeExp
import Definitions.hex_94.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_DofComm
import Theorems.hex_1f.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_ezF
import Theorems.hex_84.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_ez_y
import Theorems.hex_82.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_d_y
import Theorems.hex_cd.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_d_F
import Theorems.hex_04.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_ez_Ar
import Theorems.hex_7e.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_ez_dF
import Theorems.hex_cd.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_C_cc_jac
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_16.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cz1
import Theorems.hex_69.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_add
import Theorems.hex_03.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_mul
import Theorems.hex_e3.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_sum
import Theorems.hex_bd.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_jac_F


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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.LogPf
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
variable {k : Type} [CommRing k] {d : ℕ} (G : FGLaw k d)
namespace ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
theorem _root_.solution (b i j : Fin d) :
    ∑ c, Jac G c b * pderiv k ((0 : Fin 1), c) (Jac G j i) =
      ev (n := 1) ![pt k d 0, 0] (pderiv k ((1 : Fin 2), b) (Ar G j i)) +
      ∑ c, Jac G j c * C (constantCoeff (pderiv k ((0 : Fin 1), b) (Jac G c i))) := by
  have h := congrArg (fun f => ev (n := 1) ![pt k d 0, 0] (pderiv k ((1 : Fin 2), b) f)) (jac_F G j i)
  simp only [d_F, map_sum, Derivation.leibniz, smul_eq_mul, ev_sum cz1, ev_add cz1, ev_mul cz1, ezF, ez_dF, d_y,
    ez_y, ez_Ar, C_cc_jac, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  have e : ∑ c, Jac G c b * pderiv k ((0 : Fin 1), c) (Jac G j i) =
      ∑ c, pderiv k ((0 : Fin 1), c) (Jac G j i) * Jac G c b :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e, h]
  ring
end ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
