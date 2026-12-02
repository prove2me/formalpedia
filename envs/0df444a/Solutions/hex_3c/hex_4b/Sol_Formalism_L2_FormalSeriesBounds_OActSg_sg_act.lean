-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.OActSg.sg_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:08:26.106501+00:00
-- url     : https://prove2.me/submissions/ad1f8bd2-b3f1-499c-911f-38f3a90ae9eb

import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_77.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSg
import Theorems.hex_4f.hex_11.Thm_Formalism_L2_FormalSeriesBounds_OActSg_actK_self
import Theorems.hex_1d.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_OActSg_pderiv_second_eval_first
import Theorems.hex_d2.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_OActSg_pderiv_second_eval_second
import Theorems.hex_a7.hex_55.Thm_Formalism_L2_FormalSeriesBounds_OActSg_eval_first_then_zero
import Theorems.hex_fd.hex_76.Thm_Formalism_L2_FormalSeriesBounds_OActSg_eval_second_then_zero
import Theorems.hex_83.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_LogEx_constant_zero_first_zero
import Theorems.hex_25.hex_8c.Thm_Formalism_L2_FormalSeriesBounds_LogEx_eval_eval_pair
import Theorems.hex_87.hex_76.Thm_Formalism_L2_FormalSeriesBounds_LogEx_sum_d_pt_other
import Theorems.hex_21.hex_be.Thm_Formalism_L2_FormalSeriesBounds_LogEx_sum_d_pt_self
import Theorems.hex_e8.hex_c6.Thm_Formalism_L2_FormalSeriesBounds_OActLog_cc_pderiv
import Theorems.hex_28.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_const_ev
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_69.hex_19.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_mul
import Theorems.hex_99.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sgP
import Theorems.hex_4c.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sub
import Theorems.hex_13.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sum
import Theorems.hex_af.hex_44.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_h_const
import Theorems.hex_6b.hex_78.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_C_mul
import Theorems.hex_5f.hex_a0.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_X
import Theorems.hex_cd.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_ev
import Theorems.hex_a6.hex_52.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_neg
import Theorems.hex_dd.hex_1c.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_pderiv
import Theorems.hex_09.hex_f6.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_sum
import Theorems.hex_7a.hex_31.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_zero
import Theorems.hex_d7.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_eval_pair
import Theorems.hex_f8.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_expS
import Theorems.hex_67.hex_49.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_toK_self
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.OActSg
open PartialDerivEval LogEx OActLog
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.OActSg
theorem _root_.solution (Y : FBChart C V O dd) (α : O) (v : Fin dd → C) (hv : ∀ i, V.Ge 0 (v i)) :
    IntS V (ev (n := 1) ![Y.B.A.act α] (Y.sgP v) - Y.sgP (linAct (Y.B.A.act (star α)) v)) := by
  set φ := Y.B.A.act α with hφdef
  set ψ := Y.B.A.act (star α) with hψdef
  have hφ0 : ∀ j, constantCoeff (φ j) = 0 := Y.B.A.const α
  have hψ0 : ∀ j, constantCoeff (ψ j) = 0 := Y.B.A.const (star α)
  set A : Pt C 2 dd := comp1 φ (pt C (n := 2) dd 0) with hA
  set Bp : Pt C 2 dd := comp1 ψ (pt C (n := 2) dd 1) with hBp
  have hA0 : ∀ j, constantCoeff (A j) = 0 := fun j => const_ev (z0_1 _ (coordinate_point_constantCoeff 0)) (hφ0 j)
  have hB0 : ∀ j, constantCoeff (Bp j) = 0 := fun j => const_ev (z0_1 _ (coordinate_point_constantCoeff 1)) (hψ0 j)
  have hZA : Z0 (![A, pt C dd 1] : Fin 2 → Pt C 2 dd) := by
    intro k j; fin_cases k
    · exact hA0 j
    · exact z0_pt 1 j
  have hZB : Z0 (![pt C dd 0, Bp] : Fin 2 → Pt C 2 dd) := by
    intro k j; fin_cases k
    · exact z0_pt 0 j
    · exact hB0 j
  set H : PS C 2 dd := ev (n := 2) ![A, pt C dd 1] Y.h - ev (n := 2) ![pt C dd 0, Bp] Y.h with hH
  have had : Y.B.ad α = FB.expS C H := by
    have := Y.gauge.ad α; rwa [toK_self, actK_self, actK_self] at this
  have hH0 : constantCoeff H = 0 := by
    rw [hH, map_sub, const_ev hZA (h_const Y), const_ev hZB (h_const Y), sub_zero]

  have t1 : ∀ i, ev (n := 1) ![pt C dd 0, 0] (pderiv C ((1 : Fin 2), i) (ev (n := 2) ![A, pt C dd 1] Y.h)) =
      ev (n := 1) ![φ, 0] (pderiv C ((1 : Fin 2), i) Y.h) := by
    intro i
    rw [pderiv_eval_pair hZA]
    have e1 : ∑ j, ev (n := 2) ![A, pt C dd 1] (pderiv C ((0 : Fin 2), j) Y.h) *
        pderiv C ((1 : Fin 2), i) ((![A, pt C dd 1] : Fin 2 → Pt C 2 dd) 0 j) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [show ((![A, pt C dd 1] : Fin 2 → Pt C 2 dd) 0 j) = ev (n := 2) ![pt C dd 0] (φ j) from rfl, pderiv_second_eval_first,
          mul_zero]
    rw [e1, zero_add]
    rw [show (∑ j, ev (n := 2) ![A, pt C dd 1] (pderiv C ((1 : Fin 2), j) Y.h) *
        pderiv C ((1 : Fin 2), i) ((![A, pt C dd 1] : Fin 2 → Pt C 2 dd) 1 j)) =
        ∑ j, ev (n := 2) ![A, pt C dd 1] (pderiv C ((1 : Fin 2), j) Y.h) * pderiv C ((1 : Fin 2), i) (pt C dd 1 j) from rfl,
      sum_d_pt_self]
    exact eval_eval_pair hZA constant_zero_first_zero (a' := φ) (b' := 0)
      (fun j => eval_first_then_zero (φ j)) (fun j => ev_X constant_zero_first_zero 1 j) _
  have t2 : ∀ i, ev (n := 1) ![pt C dd 0, 0] (pderiv C ((1 : Fin 2), i) (ev (n := 2) ![pt C dd 0, Bp] Y.h)) =
      ∑ j, ev (n := 1) ![pt C dd 0, 0] (pderiv C ((1 : Fin 2), j) Y.h) * MvPowerSeries.C (linM ψ j i) := by
    intro i
    rw [pderiv_eval_pair hZB]
    rw [show (∑ j, ev (n := 2) ![pt C dd 0, Bp] (pderiv C ((0 : Fin 2), j) Y.h) *
        pderiv C ((1 : Fin 2), i) ((![pt C dd 0, Bp] : Fin 2 → Pt C 2 dd) 0 j)) =
        ∑ j, ev (n := 2) ![pt C dd 0, Bp] (pderiv C ((0 : Fin 2), j) Y.h) * pderiv C ((1 : Fin 2), i) (pt C dd 0 j) from rfl,
      sum_d_pt_other (0 : Fin 2) 1 (by decide), zero_add, ev_sum constant_zero_first_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ((![pt C dd 0, Bp] : Fin 2 → Pt C 2 dd) 1 j) = ev (n := 2) ![pt C dd 1] (ψ j) from rfl, pderiv_second_eval_second,
      ev_mul constant_zero_first_zero, eval_second_then_zero, cc_pderiv]
    congr 1
    exact eval_eval_pair hZB constant_zero_first_zero (a' := pt C dd 0) (b' := 0) (fun k => ev_X constant_zero_first_zero 0 k)
      (fun k => by
        show ev (n := 1) ![pt C dd 0, 0] (ev (n := 2) ![pt C dd 1] (ψ k)) = 0
        rw [eval_second_then_zero, hψ0 k, map_zero]) _
  have hi : ∀ i, ev (n := 1) ![pt C dd 0, 0] (pderiv C ((1 : Fin 2), i) (Y.B.ad α)) =
      ev (n := 1) ![φ, 0] (pderiv C ((1 : Fin 2), i) Y.h) -
        ∑ j, ev (n := 1) ![pt C dd 0, 0] (pderiv C ((1 : Fin 2), j) Y.h) * MvPowerSeries.C (linM ψ j i) := by
    intro i
    rw [had, pderiv_expS hH0, ← had, ev_mul constant_zero_first_zero, Y.B.adjoint_zero_snd, one_mul, hH, map_sub, ev_sub constant_zero_first_zero, t1, t2]
  have hl : ∀ j, linAct ψ v j = ∑ i, linM ψ j i * v i := fun j => rfl
  have e : ∑ j, MvPowerSeries.C (linAct ψ v j) * ev (n := 1) ![pt C dd 0, 0] (pderiv C ((1 : Fin 2), j) Y.h) =
      ∑ i, MvPowerSeries.C (v i) *
        ∑ j, ev (n := 1) ![pt C dd 0, 0] (pderiv C ((1 : Fin 2), j) Y.h) * MvPowerSeries.C (linM ψ j i) := by
    simp only [hl, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have key : ev (n := 1) ![φ] (Y.sgP v) - Y.sgP (linAct ψ v) =
      -∑ i, MvPowerSeries.C (v i) * ev (n := 1) ![pt C dd 0, 0] (pderiv C ((1 : Fin 2), i) (Y.B.ad α)) := by
    rw [ev_sgP Y v φ hφ0, show Y.sgP (linAct ψ v) = -∑ j, MvPowerSeries.C (linAct ψ v j) *
        ev (n := 1) ![pt C dd 0, 0] (pderiv C ((1 : Fin 2), j) Y.h) from rfl, e]
    simp only [hi, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [key]
  have hpts : ∀ k i, IntS V ((![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) k i) := by
    intro k i; fin_cases k
    · exact intS_X _
    · exact intS_zero
  exact intS_neg (intS_sum _ fun i _ => intS_C_mul (hv i) (intS_ev constant_zero_first_zero hpts (intS_pderiv (Y.intAd α) _)))
end Formalism.L2.FormalSeriesBounds.OActSg
