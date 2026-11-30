-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.biadd_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:02:51.615275+00:00
-- url     : https://prove2.me/submissions/3812b214-ba3a-422c-8606-1cbf6f7fd228

import Definitions.hex_fa.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_FirstPartialLawAtPoints
import Definitions.hex_05.hex_f6.Def_Formalism_LocalToGlobal_CharacterGerms_CoordinateChangeComp1IntertwinesAction
import Theorems.hex_e8.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_VP_biadd_both
import Theorems.hex_0a.hex_50.Thm_Formalism_BaseCaseIdentities_HasWtG_pow
import Theorems.hex_70.hex_f1.Thm_Formalism_BaseCaseIdentities_HasWt_pow
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_6d.hex_fa.Thm_Formalism_L2_FormalSeriesBounds_EqOn_pow
import Theorems.hex_e7.hex_a2.Thm_Formalism_L2_FormalSeriesBounds_EqOn_prod
import Theorems.hex_5f.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_IsIU_prod
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_9b.hex_45.Thm_Formalism_L2_FormalSeriesBounds_VP_Aterm_eq
import Theorems.hex_97.hex_5e.Thm_Formalism_L2_FormalSeriesBounds_VP_actAt_subst
import Theorems.hex_dc.hex_8f.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_actAt
import Theorems.hex_d6.hex_e3.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_hAt
import Theorems.hex_e6.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_hL
import Theorems.hex_e7.hex_40.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_pt
import Theorems.hex_c3.hex_42.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_pull1Pt
import Theorems.hex_66.hex_97.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_smul
import Theorems.hex_49.hex_2c.Thm_Formalism_L2_FormalSeriesBounds_VP_compose_one_action_eq_actAt
import Theorems.hex_b8.hex_00.Thm_Formalism_L2_FormalSeriesBounds_VP_eval_two_points_eq_subst
import Theorems.hex_3d.hex_c0.Thm_Formalism_L2_FormalSeriesBounds_VP_expS_eq
import Theorems.hex_05.hex_fd.Thm_Formalism_L2_FormalSeriesBounds_VP_exp_nsmul
import Theorems.hex_ce.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_VP_good_sumL
import Theorems.hex_e0.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_VP_hAt_subst
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_f3.hex_a4.Thm_Formalism_L2_FormalSeriesBounds_VP_intInv
import Theorems.hex_73.hex_81.Thm_Formalism_L2_FormalSeriesBounds_VP_pullback_one_var_mul
import Theorems.hex_d0.hex_7d.Thm_Formalism_L2_FormalSeriesBounds_VP_pullback_one_var_prod
import Theorems.hex_9e.hex_44.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_exp
import Theorems.hex_45.hex_aa.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_smul
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (Y : FBChart C V O dd) (p : ∀ o, PairData Y d (I o)) (hS : SumProjSt Y p) : BiaddSt Y p := by
  intro hs π hπ
  have hgood : ∀ a ∈ projList π, VP.GoodPt V a := by
    intro a ha
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
    exact ⟨hπ.cc s.1 s.2, hπ.int s.1 s.2⟩
  have hσ := VP.good_sumL Y _ hgood
  obtain ⟨U, hU, e⟩ := VP.biadd_both Y Y.w0 (projList π) hgood
  obtain ⟨U', hU'i, hUU⟩ := VP.intInv (hU.1.pow Y.k) (by rw [map_pow, V.v.map_pow, hU.2, smul_zero])
  have hU'0 : V.v (MvPowerSeries.constantCoeff U') = 0 := by
    have h1 := congrArg (fun x => V.v (MvPowerSeries.constantCoeff x)) hUU
    simp only [map_mul, map_pow, map_one, V.v.map_mul, V.v.map_pow, V.v.map_one, hU.2, smul_zero, add_zero] at h1
    exact h1
  refine ⟨U', ⟨hU'i, hU'0⟩, ?_⟩
  set σ := VP.sumL Y (projList π) with hσd
  have cσ := VP.cc_hAt Y hσ.1 (VP.cc_actAt Y Y.w0 hσ.1)

  have e1 : mvExp ((Y.k : C) • VP.hAt Y σ (VP.actAt Y Y.w0 σ)) =
      U' * ∏ s : Orb × Fin 2, ∏ s' : Orb × Fin 2, Aterm Y π s s' := by
    have e2 : (∏ s : Orb × Fin 2, ∏ s' : Orb × Fin 2, Aterm Y π s s') =
        (mvExp (VP.hAt Y σ (VP.actAt Y Y.w0 σ)) * U) ^ Y.k := by
      rw [e]
      unfold projList
      simp only [List.map_map]
      rw [Finset.prod_map_toList, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun s _ => ?_
      show _ = ((((Finset.univ : Finset (Orb × Fin 2)).toList.map _).prod) ^ Y.k)
      rw [Finset.prod_map_toList, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun s' _ => ?_
      rw [VP.Aterm_eq Y π hπ.cc, VP.exp_nsmul (VP.cc_hAt Y (hπ.cc _ _) (VP.cc_actAt Y _ (hπ.cc _ _)))]
      rfl
    rw [e2, mul_pow, ← VP.exp_nsmul cσ]
    calc mvExp ((Y.k : C) • VP.hAt Y σ (VP.actAt Y Y.w0 σ))
        = (U' * U ^ Y.k) * mvExp ((Y.k : C) • VP.hAt Y σ (VP.actAt Y Y.w0 σ)) := by rw [hUU, one_mul]
      _ = U' * (mvExp ((Y.k : C) • VP.hAt Y σ (VP.actAt Y Y.w0 σ)) * U ^ Y.k) := by ring

  have hA := VP.cc_pull1Pt Y p
  have k0 := VP.cc_pt (C := C) (dd := dd) (0 : Fin 1)
  have hLeq : Y.B.hL C Y.h Y.w0 = VP.hAt Y (pt C dd (0 : Fin 1)) (VP.actAt Y Y.w0 (pt C dd (0 : Fin 1))) := by
    unfold FB.hL
    rw [VP.eval_two_points_eq_subst _ _ _ rfl, VP.compose_one_action_eq_actAt]
    rfl
  have hpt : (fun i => MvPowerSeries.subst (fun q : Fin 1 × Fin dd => expAll Y p q.2) (pt C dd (0 : Fin 1) i)) =
      fun i => MvPowerSeries.subst (fun q : Fin 1 × Fin dd => expAll Y p q.2) (σ i) := funext fun i => hS hs π hπ i
  have e3 : pull1 Y p (FB.expS C ((Y.k : C) • Y.B.hL C Y.h Y.w0)) =
      pull1 Y p (mvExp ((Y.k : C) • VP.hAt Y σ (VP.actAt Y Y.w0 σ))) := by
    rw [VP.expS_eq _ (VP.cc_smul _ (VP.cc_hL Y)), hLeq]
    unfold pull1
    rw [VP.subst_exp hA (VP.cc_smul _ (VP.cc_hAt Y k0 (VP.cc_actAt Y _ k0))), VP.subst_exp hA (VP.cc_smul _ cσ),
      VP.subst_smul hA, VP.subst_smul hA, VP.hAt_subst Y hA k0 (VP.cc_actAt Y _ k0),
      VP.hAt_subst Y hA hσ.1 (VP.cc_actAt Y _ hσ.1)]
    have a1 : (fun i => MvPowerSeries.subst (fun q : Fin 1 × Fin dd => expAll Y p q.2)
        (VP.actAt Y Y.w0 (pt C dd (0 : Fin 1)) i)) =
        fun i => MvPowerSeries.subst (fun q : Fin 1 × Fin dd => expAll Y p q.2) (VP.actAt Y Y.w0 σ i) := by
      funext i
      rw [VP.actAt_subst Y hA k0, VP.actAt_subst Y hA hσ.1, hpt]
    rw [a1, hpt]
  rw [e3, e1, VP.pullback_one_var_mul, VP.pullback_one_var_prod]
  congr 1
  exact Finset.prod_congr rfl fun s _ => VP.pullback_one_var_prod Y p _ _
end Formalism.L2.FormalSeriesBounds
