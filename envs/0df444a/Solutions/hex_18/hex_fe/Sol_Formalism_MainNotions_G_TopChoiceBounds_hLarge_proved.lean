-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.hLarge_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:24:05.290571+00:00
-- url     : https://prove2.me/submissions/8d885f63-128d-4980-9175-fafa0539733c

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_13.hex_97.Thm_P2M_Formalism_MainNotions_G_TopChoiceBounds_x_pos__c56f6078d2a4
import Theorems.hex_c0.hex_72.Thm_Formalism_MainNotions_G_TopChoiceBounds_one_lt_a
import Theorems.hex_85.hex_fd.Thm_P2M_Formalism_MainNotions_G_TopChoiceBounds_scale_b__nonneg__2716e6d3b93d
import Theorems.hex_a7.hex_37.Thm_P2M_Formalism_MainNotions_G_TopChoiceBounds_w___nonneg__5c94791f9981
import Theorems.hex_6e.hex_19.Thm_Formalism_MainNotions_G_TopChoiceBounds_bl_Nm_le_Sc
import Theorems.hex_2a.hex_87.Thm_Formalism_MainNotions_G_TopChoiceBounds_kappa_le_Sc
import Theorems.hex_37.hex_d9.Thm_P2M_Formalism_MainNotions_G_TopChoiceBounds_w___le__c0cbb43977ee
import Theorems.hex_6c.hex_27.Thm_P2M_Formalism_MainNotions_G_TopChoiceBounds_two_b__le_a__099453677d16
import Theorems.hex_de.hex_c5.Thm_P2M_Formalism_MainNotions_G_TopChoiceBounds_fill_nonneg__dbc5e6091074
import Theorems.hex_bf.hex_23.Thm_Formalism_MainNotions_G_TopChoiceBounds_sq_sub_one_pos_and_mul_le
import Theorems.hex_e7.hex_89.Thm_Formalism_MainNotions_G_TopChoiceBounds_bl_Nv_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ec.hex_0a.Thm_P2M_Formalism_BasicNotions_Ranks_n_pos__21ca74dd4535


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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (X : Inst D L) (K : Consts) (hK : K.Nonneg) (h1 : 1 ≤ K.Pr1)
    (P : ParameterChoice' D L) :
    ∀ (w : D.what₂.places.Pl), Real.logb (D.what₂.places.resChar w) (2 * L.sc.a) < 1 →
      ∀ t0 ∈ reps X (D.what₂.places.resChar w), ∀ j ∈ SizeData₂.lifts D,
        gU X K (aL L) (bL L) (D.what₂.places.resChar w) j t0 - Pr X K (bL L) (D.what₂.places.resChar w) j t0 ≤ 0 ∧
        g0 X K (aL L) (bL L) (D.what₂.places.resChar w) j t0 ≤ 0 := by
  classical
  intro w hlog t0 _ j hj
  set p : ℕ := D.what₂.places.resChar w with hpdef
  have hp : p.Prime := D.what₂.places.resChar_prime w
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hdl1, hdl2, hPr1, _⟩ := hK
  obtain ⟨hk, hN, hSc⟩ := bl_Nm_le_Sc P
  have hn : 1 ≤ D.R.n := D.R.n_pos'
  obtain ⟨hw1, hw2⟩ := w''_le₂ L.sc D.R.n hn
  have hkS := P.kS_le
  have hab := two_b'_le_a₂ L.sc
  have hx := x_pos₂ L.sc
  have ha := one_lt_a L.sc
  have hb' := scale_b'_nonneg₂ L.sc
  have hw0 := w''_nonneg₂ L.sc D.R.n
  have hη := L.etaSz_pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpa : 2 * L.sc.a < p := by
    have := (Real.logb_lt_iff_lt_rpow hp1 (by linarith : (0 : ℝ) < 2 * L.sc.a)).1 hlog
    rwa [Real.rpow_one] at this
  have hkSc : 5 * L.Sc ≤ (D.R.k : ℝ) * L.Sc := mul_le_mul_of_nonneg_right hk (by linarith)
  have hw500 : 500 ≤ L.sc.w'' D.R.n := by linarith
  have hlg : 0 ≤ Real.logb p (2 * L.sc.a) := Real.logb_nonneg hp1 (by linarith)
  have hNm0 : 0 ≤ Nm D := by unfold Nm; exact Nat.cast_nonneg _
  have hcG : 0 ≤ cG L := by unfold cG; linarith
  have hTT : ∀ s ∈ topsOn X p t0, s ∈ D.host.TT := fun s hs => (Finset.mem_filter.1 hs).1
  have hal : ∀ s ∈ topsOn X p t0, 0 ≤ al L (aL L) s ∧ al L (aL L) s ≤ 6 / 5 * L.sc.a := by
    intro s hs
    have h1 : aL L s = L.aT ⟨s, hTT s hs⟩ := by unfold aL; rw [dif_pos (hTT s hs)]
    obtain ⟨h2, h3⟩ := L.aT_win ⟨s, hTT s hs⟩
    have h4 : L.sc.a / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2)) ≤ L.sc.a / 5 := by
      apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
      have : 1 ≤ L.sc.x ^ (Scale.A / 2) := Real.one_le_rpow L.sc.one_lt_alt.le (by unfold Scale.A; norm_num)
      nlinarith
    unfold al cG
    rw [h1]
    constructor <;> linarith
  have hdl : 0 ≤ dl X K p t0 := by
    unfold dl
    have h1 : 0 ≤ K.dl1 * (nP D p : ℝ) * Nm D ^ 2 * Real.logb p (2 * L.sc.a) :=
      mul_nonneg (mul_nonneg (mul_nonneg hdl1 (Nat.cast_nonneg _)) (by positivity)) hlg
    have h2 : 0 ≤ K.dl2 * (Nv X p t0 : ℝ) * Real.logb p (2 * L.sc.a) ^ 2 :=
      mul_nonneg (mul_nonneg hdl2 (Nat.cast_nonneg _)) (by positivity)
    linarith
  have hcap : ∀ (s : HH D) (e : ℕ), 1 ≤ capU X (bL L) p j s e := by
    intro s e
    unfold capU fillG cG
    have := fill_nonneg₂ X j (partner D p s e)
    have := kappa_le_Sc P j hj
    linarith
  have hgU : gU X K (aL L) (bL L) p j t0 ≤ gam p * ∑ s ∈ topsOn X p t0, al L (aL L) s := by
    unfold gU
    refine le_trans (sub_le_self _ hdl) (sub_le_self _ ?_)
    apply Finset.sum_nonneg
    intro s hs
    apply tsum_nonneg
    intro e
    split_ifs
    · apply le_min
      · exact div_nonneg (hal s (Finset.mem_filter.1 hs).1).1 (by positivity)
      · linarith [hcap s e]
    · exact le_rfl
  have hbase : 1 ≤ L.sc.w'' D.R.n + L.etaSz + cG L + Nm D := by linarith
  have hNvn : (Nv X p t0 : ℝ) ≤ (nP D p : ℝ) := by exact_mod_cast bl_Nv_le X p t0
  have hNv0 : (0 : ℝ) ≤ (Nv X p t0 : ℝ) := Nat.cast_nonneg _
  have hnP0 : (0 : ℝ) ≤ (nP D p : ℝ) := Nat.cast_nonneg _
  have hPr : (Nv X p t0 : ℝ) ≤ Pr X K (bL L) p j t0 := by
    unfold Pr
    split_ifs with h0
    · have hs0 : 0 ≤ ∑ s ∈ (topsOn X p t0).filter (fun s => ¬ IsV X p s),
          (fillG X (bL L) j (false, s) - (bL L s : ℝ)) := by
        apply Finset.sum_nonneg
        intro s hs
        have hs' := hTT s (Finset.mem_filter.1 hs).1
        have h1 : fill X (bL L) j (false, s) = (bL L s : ℝ) + X.off j (false, s) := by
          unfold fill
          rw [if_pos ⟨rfl, hs'⟩]
        have h2 := (X.off_top j (false, s) ⟨rfl, hs'⟩).1
        have h3 := kappa_le_Sc P j hj
        unfold fillG
        rw [h1]
        linarith
      have h3 : (nP D p : ℝ) ≤ K.Pr1 * (nP D p : ℝ) * (L.sc.w'' D.R.n + L.etaSz + cG L + Nm D) := by
        have h4 : (nP D p : ℝ) ≤ K.Pr1 * (nP D p : ℝ) := le_mul_of_one_le_left hnP0 h1
        have h5 : K.Pr1 * (nP D p : ℝ) ≤ K.Pr1 * (nP D p : ℝ) * (L.sc.w'' D.R.n + L.etaSz + cG L + Nm D) :=
          le_mul_of_one_le_right (by linarith) hbase
        linarith
      linarith
    · have hr : (1 : ℝ) ≤ (rG L.sc : ℝ) := by
        have : 1 ≤ rG L.sc := by unfold rG; omega
        exact_mod_cast this
      have hb1 : (1 : ℝ) ≤ L.sc.b' := by linarith
      have h3 : (Nv X p t0 : ℝ) ≤ (Nv X p t0 : ℝ) * (2 * L.sc.b' + cG L) +
          (nP D p : ℝ) * (L.sc.w'' D.R.n + L.etaSz + cG L + Nm D) := by
        have h4 : (Nv X p t0 : ℝ) ≤ (Nv X p t0 : ℝ) * (2 * L.sc.b' + cG L) :=
          le_mul_of_one_le_right hNv0 (by linarith)
        have h5 : 0 ≤ (nP D p : ℝ) * (L.sc.w'' D.R.n + L.etaSz + cG L + Nm D) := mul_nonneg hnP0 (by linarith)
        linarith
      have h7 : 0 ≤ (Nv X p t0 : ℝ) * (2 * L.sc.b' + cG L) +
          (nP D p : ℝ) * (L.sc.w'' D.R.n + L.etaSz + cG L + Nm D) := by linarith
      have h8 := le_mul_of_one_le_left h7 hr
      linarith
  have hgam : 0 ≤ gam p ∧ gam p * (6 / 5 * L.sc.a) ≤ 1 := by
    obtain ⟨hd, hle⟩ := sq_sub_one_pos_and_mul_le hp2 hpa
    unfold gam
    refine ⟨div_nonneg hp0.le hd.le, ?_⟩
    rw [div_mul_eq_mul_div, div_le_one hd]
    exact hle
  have hsum : ∑ s ∈ topsOn X p t0, al L (aL L) s ≤ (Nv X p t0 : ℝ) * (6 / 5 * L.sc.a) := by
    unfold Nv
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun s hs => (hal s hs).2)
  constructor
  · have h4 := mul_le_mul_of_nonneg_left hsum hgam.1
    have h5 := mul_le_mul_of_nonneg_left hgam.2 hNv0
    have h6 : gam p * ((Nv X p t0 : ℝ) * (6 / 5 * L.sc.a)) = (Nv X p t0 : ℝ) * (gam p * (6 / 5 * L.sc.a)) := by ring
    linarith
  · unfold g0
    have hz : ∑ s ∈ topsOn X p t0, ∑' e : ℕ,
        (if Odd e ∧ ¬ Excl D p s e then max 0 (al L (aL L) s / (p : ℝ) ^ e - capU X (bL L) p j s e) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      have hf : (fun e : ℕ => if Odd e ∧ ¬ Excl D p s e then
          max 0 (al L (aL L) s / (p : ℝ) ^ e - capU X (bL L) p j s e) else 0) = fun _ => (0 : ℝ) := by
        funext e
        split_ifs with he
        · apply max_eq_left
          have he0 : e ≠ 0 := by
            rintro rfl
            exact (Nat.not_odd_iff_even.2 (by decide)) he.1
          have hpe : (p : ℝ) ≤ (p : ℝ) ^ e := le_self_pow₀ hp1.le he0
          have hq : al L (aL L) s / (p : ℝ) ^ e ≤ 1 := by
            rw [div_le_one (by positivity)]
            have := (hal s hs).2
            linarith
          linarith [hcap s e]
        · rfl
      rw [hf, tsum_zero]
    rw [hz]
    linarith
end Formalism.MainNotions.G.TopChoiceBounds
