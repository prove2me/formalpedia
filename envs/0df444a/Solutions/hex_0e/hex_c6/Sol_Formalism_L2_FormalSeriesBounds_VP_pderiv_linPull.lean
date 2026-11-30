-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.pderiv_linPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:21:53.74866+00:00
-- url     : https://prove2.me/submissions/f74d346c-00ef-4f2c-914f-655263210ef5

import Definitions.hex_ac.hex_2f.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfUnitGerm
import Definitions.hex_38.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValG
import Theorems.hex_a5.hex_8b.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_linPt
import Theorems.hex_3b.hex_1b.Thm_Formalism_L2_FormalSeriesBounds_VP_linear_pullback_eval_point_zero
import Theorems.hex_d8.hex_2b.Thm_Formalism_L2_FormalSeriesBounds_VP_og
import Theorems.hex_c8.hex_61.Thm_Formalism_L2_FormalSeriesBounds_expODE
import Theorems.hex_9f.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_pderiv_subst
import Theorems.hex_76.hex_a6.Thm_Formalism_L2_FormalSeriesBounds_pderiv_subst_linS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  {Var : Type} [Fintype Var] {n : ℕ}
variable (Y : FBChart C V O dd) (M : Var → Fin n × Fin dd → C)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (x : Var) (F : PS C n dd) :
    MvPowerSeries.pderiv C x (linPull Y M F) =
      ∑ b, ∑ j, (∑ i, MvPowerSeries.C (M x (b, i)) * RR Y M b i j) *
        linPull Y M (MvPowerSeries.pderiv C (b, j) F) := by
  have hE := expODE Y
  unfold ExpODESt at hE
  have hJ : ∀ b j, MvPowerSeries.pderiv C x (linPt Y M (b, j)) =
      ∑ i, MvPowerSeries.C (M x (b, i)) * RR Y M b i j := by
    intro b j
    simp only [linPt, e, hE, pderiv_subst_linS, colLin, RR, linear_pullback_eval_point_zero, MvPowerSeries.smul_eq_C_mul]
  unfold linPull
  rw [pderiv_subst (VP.og (cc_linPt Y M)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hJ b j]
end Formalism.L2.FormalSeriesBounds.VP
