-- Prove2me | solution 1 for Formalism.L2.DIV.Cons.log_DGam_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:00:23.74385+00:00
-- url     : https://prove2.me/submissions/2578fbdb-da41-462c-ab40-97736416876e

import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
import Definitions.hex_81.hex_d1.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBDGam
import Theorems.hex_fe.hex_96.Thm_Formalism_HC_Frame_natCard_GG
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.BasicNotions Formalism.MainNotions
noncomputable section
namespace Formalism.L2.DIV.Cons
open Formalism.L2.DIV
variable {D : D7}
private theorem four_n_le_cond (D : D7) : 4 * D.R.n ≤ D.host.QS * D.host.q * D.host.d := by
  have hN : D.host.QS * D.host.q * D.host.d ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero D.host.QS_pos.ne' D.host.hyp.1.ne_zero) D.host.hyp.2.1.ne_zero
  haveI : NeZero (D.host.QS * D.host.q * D.host.d) := ⟨hN⟩
  have h1 : Nat.card D.R.toFrame.GG ≤ Nat.card (ZMod (D.host.QS * D.host.q * D.host.d))ˣ :=
    Nat.card_le_card_of_surjective _ D.host.der.art_surj
  have h2 : Nat.card (ZMod (D.host.QS * D.host.q * D.host.d))ˣ ≤ Nat.card (ZMod (D.host.QS * D.host.q * D.host.d)) :=
    Nat.card_le_card_of_injective _ Units.val_injective
  rw [Nat.card_zmod] at h2
  rw [D.R.toFrame.natCard_GG] at h1
  exact h1.trans h2
end Formalism.L2.DIV.Cons
end
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Cons
open Formalism.L2.DIV
variable {D : D7}
namespace Formalism.L2.DIV.Cons
theorem _root_.solution (L : SizeData₂ D) (hSC : SizeCond L) (C : ℝ) (hC : 0 ≤ C) (hF : FactDGam D C) (u : D.what₂.Word)
    (Del h0 : ℕ) (Nc : ℝ) (hNc : 0 ≤ Nc) :
    Real.log ((D.mem u).C.DGam : ℝ) ≤ 9 * C * (ofRecord D L Del h0).unitE Nc := by
  have h := hF u
  have hx1 : 1 ≤ L.sc.x := le_of_lt L.sc.one_lt_alt
  have hX1 : (1 : ℝ) ≤ L.sc.x ^ L.sc.eps := Real.one_le_rpow hx1 L.sc.eps_pos.le
  have hq : (1 : ℝ) ≤ D.host.q := by exact_mod_cast D.host.hyp.1.one_lt.le
  have hd : (1 : ℝ) ≤ D.host.d := by exact_mod_cast D.host.hyp.2.1.one_lt.le
  have hn : (1 : ℝ) ≤ D.R.n := by
    have : 1 ≤ D.R.n := D.R.ord_pos
    exact_mod_cast this
  have hnq : (1 : ℝ) ≤ (D.R.n : ℝ) * D.host.q := by nlinarith
  have h4c : 4 * (D.R.n : ℝ) ≤ szCond L := by
    have h4 : ((4 * D.R.n : ℕ) : ℝ) ≤ ((D.host.QS * D.host.q * D.host.d : ℕ) : ℝ) :=
      Nat.cast_le.2 (four_n_le_cond D)
    push_cast at h4
    exact h4
  have hc1 : (1 : ℝ) ≤ szCond L := by linarith
  have hfc : (D.R.f : ℝ) ≤ szCond L := by
    unfold Ranks.f
    push_cast
    linarith
  have hkt : D.R.k + D.R.m + 4 ≤ D.R.t := by
    have := D.R.rank_add_five_le
    have := D.R.two_le_m
    omega
  have h2m := D.R.two_le_m
  have ht5 : (5 : ℝ) ≤ D.R.t := by exact_mod_cast (by omega : 5 ≤ D.R.t)
  have hk : (D.R.k : ℝ) ≤ D.R.t := by exact_mod_cast (by omega : D.R.k ≤ D.R.t)
  have hm : (D.R.m : ℝ) ≤ D.R.t := by exact_mod_cast (by omega : D.R.m ≤ D.R.t)
  have hm0 : (0 : ℝ) ≤ D.R.m := Nat.cast_nonneg _
  have hN : (D.R.N D.R.m : ℝ) ≤ 3 * (D.R.t : ℝ) ^ 2 := by
    unfold Ranks.N
    push_cast
    nlinarith
  have hN1 : (1 : ℝ) ≤ (D.R.N D.R.m : ℝ) := by
    have : 1 ≤ D.R.N D.R.m := by unfold Ranks.N; have := D.R.m_add_three_le_k; omega
    exact_mod_cast this
  have hf1 : (1 : ℝ) ≤ D.R.f := by
    have : 1 ≤ D.R.f := by unfold Ranks.f; have : 1 ≤ D.R.n := D.R.ord_pos; omega
    exact_mod_cast this
  have ht0 : (0 : ℝ) ≤ D.R.t := by linarith
  have h36 : szCond L ≤ szCond L ^ 36 := le_self_pow₀ hc1 (by norm_num)
  have ht150 : (D.R.t : ℝ) ^ 2 ≤ (D.R.t : ℝ) ^ 150 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hSC' : szCond L ^ 36 * (D.R.t : ℝ) ^ 150 ≤ Real.sqrt L.sc.b := hSC
  set a : ℝ := (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) with ha
  have ha1 : (1 : ℝ) ≤ a := by nlinarith
  have hab : a ≤ 3 * Real.sqrt L.sc.b := by
    have e1 : a ≤ szCond L ^ 36 * (3 * (D.R.t : ℝ) ^ 150) := by
      have h1 : (D.R.N D.R.m : ℝ) ≤ 3 * (D.R.t : ℝ) ^ 150 := by linarith
      have h2 : (0 : ℝ) ≤ (D.R.N D.R.m : ℝ) := by linarith
      calc a = (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) := rfl
        _ ≤ szCond L ^ 36 * (3 * (D.R.t : ℝ) ^ 150) :=
          mul_le_mul (hfc.trans h36) h1 h2 (by positivity)
    nlinarith
  have hb1 : (1 : ℝ) ≤ L.sc.b := by
    unfold Scale.b
    exact Real.one_le_exp (by unfold Scale.L; exact Real.rpow_nonneg (by linarith) _)
  have hsb : Real.sqrt L.sc.b ≤ L.sc.b := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  set X := L.sc.x ^ L.sc.eps with hXdef
  have hlogb : Real.log L.sc.b = X := by
    unfold Scale.b Scale.L
    rw [Real.log_exp]
  have hloga : Real.log a ≤ 3 * X := by
    have hs0 : 0 < Real.sqrt L.sc.b := Real.sqrt_pos.2 (by linarith)
    have e1 : Real.log a ≤ Real.log (3 * Real.sqrt L.sc.b) := Real.log_le_log (by linarith) hab
    rw [Real.log_mul (by norm_num) hs0.ne', Real.log_sqrt (by linarith), hlogb] at e1
    have e2 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hla0 : (0 : ℝ) ≤ Real.log a := Real.log_nonneg ha1
  have hU : (ofRecord D L Del h0).unitE Nc = X * ((D.R.f : ℝ) * D.R.m * L.sc.b * X + Nc) := rfl
  rw [hU]
  have hm1 : (1 : ℝ) ≤ D.R.m := by exact_mod_cast (by have := D.R.two_le_m; omega : 1 ≤ D.R.m)
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hkey : a * Real.log a ≤ 9 * (L.sc.b * X) := by
    have e1 : a * Real.log a ≤ (3 * Real.sqrt L.sc.b) * (3 * X) :=
      mul_le_mul hab hloga hla0 (by positivity)
    have e2 : Real.sqrt L.sc.b * X ≤ L.sc.b * X := mul_le_mul_of_nonneg_right hsb hX0
    have e3 : (3 * Real.sqrt L.sc.b) * (3 * X) = 9 * (Real.sqrt L.sc.b * X) := by ring
    linarith
  have hbX : L.sc.b * X ≤ X * ((D.R.f : ℝ) * D.R.m * L.sc.b * X + Nc) := by
    have hfm : (1 : ℝ) ≤ (D.R.f : ℝ) * D.R.m := one_le_mul_of_one_le_of_one_le hf1 hm1
    have hfmX : (1 : ℝ) ≤ (D.R.f : ℝ) * D.R.m * X := one_le_mul_of_one_le_of_one_le hfm hX1
    have hb0 : (0 : ℝ) ≤ L.sc.b := by linarith
    have e1 : L.sc.b * 1 ≤ L.sc.b * ((D.R.f : ℝ) * D.R.m * X) := mul_le_mul_of_nonneg_left hfmX hb0
    have e2 : L.sc.b * X ≤ ((D.R.f : ℝ) * D.R.m * L.sc.b * X) * X := by
      have := mul_le_mul_of_nonneg_right e1 hX0
      have e3 : L.sc.b * ((D.R.f : ℝ) * D.R.m * X) * X = ((D.R.f : ℝ) * D.R.m * L.sc.b * X) * X := by ring
      linarith
    have e4 : (0 : ℝ) ≤ X * Nc := mul_nonneg hX0 hNc
    have e5 : X * ((D.R.f : ℝ) * D.R.m * L.sc.b * X + Nc) = ((D.R.f : ℝ) * D.R.m * L.sc.b * X) * X + X * Nc := by ring
    linarith
  have hh : Real.log ((D.mem u).C.DGam : ℝ) ≤ C * (a * Real.log a) := by
    have : C * (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) * Real.log ((D.R.f : ℝ) * (D.R.N D.R.m : ℝ)) = C * (a * Real.log a) := by
      rw [ha]; ring
    linarith [h, this.le, this.ge]
  calc Real.log ((D.mem u).C.DGam : ℝ) ≤ C * (a * Real.log a) := hh
    _ ≤ C * (9 * (L.sc.b * X)) := mul_le_mul_of_nonneg_left hkey hC
    _ ≤ C * (9 * (X * ((D.R.f : ℝ) * D.R.m * L.sc.b * X + Nc))) := by gcongr
    _ = 9 * C * (X * ((D.R.f : ℝ) * D.R.m * L.sc.b * X + Nc)) := by ring
end Formalism.L2.DIV.Cons
