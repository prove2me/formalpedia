-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab.co_bracket
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:35:35.871402+00:00
-- url     : https://prove2.me/submissions/2f49a228-be5e-4ead-bf5c-3fd11af0c62e

import Definitions.hex_eb.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_ConnectionKillsSeries
import Definitions.hex_e5.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeBilinearTermEqNegDoubleSum
import Definitions.hex_12.hex_d1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogInv
import Definitions.hex_56.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeExp
import Definitions.hex_94.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_DofComm
import Theorems.hex_39.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_vf_Cmul
import Theorems.hex_3f.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_T_symm
import Theorems.hex_b2.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_Nab_vf_co_jac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.LogPf
namespace ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
section VF
variable {k : Type} [CommRing k] {τ : Type} [Fintype τ]
end VF
section Law
variable {k : Type} [CommRing k] {d : ℕ} (G : FGLaw k d)
private theorem vf_finset_sum {τ : Type} [Fintype τ] {ι : Type} (s : Finset ι) (c : τ → MvPowerSeries τ k)
    (f : ι → MvPowerSeries τ k) : vf c (∑ i ∈ s, f i) = ∑ i ∈ s, vf c (f i) := by
  simp only [vf, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
private theorem sum_mul_sum_symm_swap_of_symmetric {ι : Type} [Fintype ι] (x y : ι → PS k 1 d) (T : ι → ι → PS k 1 d)
    (hT : ∀ b i, T b i = T i b) : ∑ i, x i * ∑ b, y b * T b i = ∑ i, y i * ∑ b, x b * T b i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hT]
  ring
end Law
section Transfer
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable (k : Type) [CommRing k] [Algebra ℚ k] [Algebra R k]
end Transfer
end ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.LogPf
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
variable {k : Type} [CommRing k] {d : ℕ} (G : FGLaw k d)
namespace ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
theorem _root_.solution (u v : Fin d → k) (p : Fin 1 × Fin d) :
    vf (co G u) (co G v p) - vf (co G v) (co G u p) = 0 := by
  simp only [co, vf_finset_sum, vf_Cmul, vf_co_jac]
  rw [sub_eq_zero]
  exact sum_mul_sum_symm_swap_of_symmetric (fun i => C (v i)) (fun b => C (u b))
    (fun b i => ∑ c, Jac G c b * pderiv k ((0 : Fin 1), c) (Jac G p.2 i)) (fun b i => T_symm G b i p.2)
end ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.Nab
