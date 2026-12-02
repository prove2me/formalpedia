-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.E_D_cobd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:06:19.814303+00:00
-- url     : https://prove2.me/submissions/4dc155b9-1583-4b1f-bf39-8d2465a44f9e

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Theorems.hex_9e.hex_68.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_eval_identity_point
import Theorems.hex_6e.hex_ae.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_constant_zero_first_then_zero
import Theorems.hex_87.hex_eb.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_group_law_zero_right_one
import Theorems.hex_46.hex_b2.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_pderiv_eval_single
import Theorems.hex_cc.hex_10.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_hadd
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_69.hex_19.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_mul
import Theorems.hex_4c.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sub
import Theorems.hex_13.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sum
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
theorem _root_.solution (G : FGLaw C dd) (A : PS C 1 dd) (j : Fin dd) :
    ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) (MvPowerSeries.pderiv C ((1 : Fin 2), j) (cobd G.F A)) =
      ∑ r, MvPowerSeries.pderiv C ((0 : Fin 1), r) A *
          ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) (MvPowerSeries.pderiv C ((1 : Fin 2), j) (G.F r)) -
        ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd)
          (ev (n := 2) ![pt C dd 1] (MvPowerSeries.pderiv C ((0 : Fin 1), j) A)) := by
  unfold cobd
  rw [hadd G, map_sub, map_sub, pderiv_eval_single G.F G.const, pderiv_eval_single (pt C dd 0) (z0_pt 0),
    pderiv_eval_single (pt C dd 1) (z0_pt 1)]
  have e0 : ∀ r, MvPowerSeries.pderiv C ((1 : Fin 2), j) (pt C (n := 2) dd 0 r) = 0 := fun r =>
    MvPowerSeries.pderiv_X_of_ne (fun h' => by simp at h')
  have e1 : ∀ r, MvPowerSeries.pderiv C ((1 : Fin 2), j) (pt C (n := 2) dd 1 r) = if r = j then 1 else 0 := by
    intro r
    show MvPowerSeries.pderiv C ((1 : Fin 2), j) (MvPowerSeries.X ((1 : Fin 2), r)) = _
    split_ifs with hr
    · subst hr
      exact MvPowerSeries.pderiv_X_self
    · exact MvPowerSeries.pderiv_X_of_ne (fun h' => hr (Prod.ext_iff.1 h').2)
  simp only [e0, e1, mul_zero, Finset.sum_const_zero, sub_zero, mul_ite, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [ev_sub constant_zero_first_then_zero, ev_sum constant_zero_first_then_zero]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ev_mul constant_zero_first_then_zero, ev_ev (z0_1 _ G.const) constant_zero_first_then_zero]
  have e2 : (fun k i => ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) ((![G.F] : Fin 1 → Pt C 2 dd) k i)) =
      ![pt C dd 0] := by
    funext k i
    fin_cases k
    exact group_law_zero_right_one G i
  rw [e2, eval_identity_point]
end Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
