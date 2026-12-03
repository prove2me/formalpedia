-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab.T_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:29:58.530956+00:00
-- url     : https://prove2.me/submissions/b2d704ed-91c0-43dd-9ff6-b4b266d527a2

import Definitions.hex_eb.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ConnectionKillsSeries
import Definitions.hex_e5.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeBilinearTermEqNegDoubleSum
import Definitions.hex_12.hex_d1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogInv
import Definitions.hex_56.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeExp
import Definitions.hex_94.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_DofComm
import Theorems.hex_a3.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_cc_d_jac
import Theorems.hex_64.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_kappa_symm
import Theorems.hex_0f.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_T_eq
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_94.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_pderiv_comm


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
    ∑ c, Jac G c b * pderiv k ((0 : Fin 1), c) (Jac G j i) = ∑ c, Jac G c i * pderiv k ((0 : Fin 1), c) (Jac G j b) := by
  rw [T_eq G b i j, T_eq G i b j]
  congr 1
  · show ev (n := 1) ![pt k d 0, 0] (pderiv k ((1 : Fin 2), b) (pderiv k ((1 : Fin 2), i) (G.F j))) =
      ev (n := 1) ![pt k d 0, 0] (pderiv k ((1 : Fin 2), i) (pderiv k ((1 : Fin 2), b) (G.F j)))
    rw [pderiv_comm]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [cc_d_jac G b c i, cc_d_jac G i c b, kappa_symm G b i c]
end ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
