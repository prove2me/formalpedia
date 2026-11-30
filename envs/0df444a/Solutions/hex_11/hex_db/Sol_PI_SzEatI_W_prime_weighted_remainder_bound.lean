-- Prove2me | solution 1 for PI.SzEatI.W.prime_weighted_remainder_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:57:50.986657+00:00
-- url     : https://prove2.me/submissions/9b0ff9e6-2bf2-4468-acba-7d1b5f3eb1bd

import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_PrimeWeightedRemainderBound
import Theorems.hex_6f.hex_b7.Thm_PI_SzEatI_W_card_kindBC_le
import Theorems.hex_82.hex_a5.Thm_PI_SzEatI_W_card_topsBC_le
import Theorems.hex_92.hex_63.Thm_PI_SzEatI_W_N_le_Nm
import Theorems.hex_dc.hex_cb.Thm_PI_SzEatI_W_one_le_Nm
import Theorems.hex_66.hex_13.Thm_PI_SzEatI_W_nP_le_nW
import Theorems.hex_ce.hex_a3.Thm_PI_SzEatI_W_gam_le
import Theorems.hex_b6.hex_f4.Thm_PI_SzEatI_W_gam_nonneg
import Theorems.hex_87.hex_1f.Thm_PI_SzEatI_W_eta_le_b
import Theorems.hex_7e.hex_48.Thm_PI_SzEatI_W_Sc_le_b
import Theorems.hex_d3.hex_c5.Thm_PI_SzEatI_W_one_le_a
import Theorems.hex_d8.hex_66.Thm_PI_SzEatI_W_dec_real
import Theorems.hex_a5.hex_97.Thm_PI_SzEatI_W_iv_real
import Theorems.hex_2e.hex_a8.Thm_PI_SzEatI_W_i_real
import Theorems.hex_0c.hex_bf.Thm_PI_SzEatI_W_ii_real
import Theorems.hex_b7.hex_0a.Thm_PI_SzEatI_W_iii_real
import Theorems.hex_15.hex_76.Thm_PI_SzEatI_W_a_pos
import Theorems.hex_7a.hex_55.Thm_PI_SzEatI_W_b_pos
import Theorems.hex_50.hex_c2.Thm_PI_SzEatI_W_n_one_le
import Theorems.hex_71.hex_05.Thm_PI_SzEatI_W_one_le_b
import Theorems.hex_54.hex_99.Thm_PI_SzEatI_W_stepW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
namespace PI.SzEatI.W
theorem _root_.solution (K : Consts) (ce : ErrC) (D : D7) (L : SizeData₂ D) (hSz : Formalism.MainNotions.SizesAt L) (hbb : L.sc.b' ≤ L.sc.b)
    (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (p : ℕ) (hp : p.Prime) (hpX : (p : ℝ) ≤ L.sc.X'' D.R.n) :
    Real.log p * (rest L K ce j p - EatX L ce j p) ≤
      c1 ce * (D.R.f : ℝ) * L.sc.b * (Real.log p / p) + (D.R.f : ℝ) * Rt L K := by
  have hj' := hj
  unfold SizeData₂.lifts at hj'
  obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.1 hj'
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have hlp2 : (1 / 2 : ℝ) ≤ Real.log p := by have := Real.log_two_gt_d9; linarith
  have hlp0 : 0 < Real.log p := by linarith
  have hf0 : (0 : ℝ) ≤ (D.R.f : ℝ) := Nat.cast_nonneg _
  have hb := b_pos L
  have hb1 := one_le_b L
  have hη := eta_le_b L hSz
  have hη0 := L.etaSz_pos
  have hSc := Sc_le_b L hSz hbb
  have hSc0 := L.Sc_pos
  have hNm1 : (1 : ℝ) ≤ Nm D := one_le_Nm
  have ha1 := one_le_a L
  have hn1 : (1 : ℝ) ≤ (D.R.n : ℝ) := n_one_le
  have hdec : Real.log p * (rest L K ce j p - EatX L ce j p) =
      Real.log p * (gam p * ((topsBC D p).card : ℝ) * (L.sc.b + L.etaSz + 1 + 3 * L.Sc)) +
      Real.log p * (ce.c6 * (∑ z ∈ kindBC D p, wPl D j z) / (p : ℝ)) +
      ((kindBC D p).card : ℝ) * (D.R.N (j - 1) : ℝ) * (D.R.N j : ℝ) *
        (Real.log (4 * (nP D p : ℝ) * Nm D * L.sc.a) + Real.log p) +
      (K.dl1 * ((kindBC D p).card : ℝ) * Nm D ^ 2 * Real.log (2 * L.sc.a) +
        K.dl2 * ((topsBC D p).card : ℝ) * Real.log (2 * L.sc.a) ^ 2 / Real.log p) := by
    unfold rest EatI Real.logb
    rw [← dec_real _ (max 0 ((∑ z ∈ kindA D p, FOrb D j p z) / (nP D p : ℝ))) _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlp0.ne']
    congr 1
    ring
  have h1 := i_real (Real.log p) (gam p) ((topsBC D p).card : ℝ) (L.sc.b + L.etaSz + 1 + 3 * L.Sc) p
    (D.R.f : ℝ) L.sc.b hlp0.le hp0 (gam_le p hp.two_le) (gam_nonneg p hp.two_le) (card_topsBC_le p)
    (Nat.cast_nonneg _) (by linarith) (by linarith)
  have hw : ∀ z ∈ kindBC D p, 0 ≤ wPl D j z ∧ wPl D j z ≤ 5 * L.sc.b := fun z _ => by
    have := stepW D L hSz hbb j hj z
    exact ⟨this.1, by linarith [this.2]⟩
  have hs0 : 0 ≤ ∑ z ∈ kindBC D p, wPl D j z := Finset.sum_nonneg fun z hz => (hw z hz).1
  have hs : ∑ z ∈ kindBC D p, wPl D j z ≤ (D.R.f : ℝ) * (5 * L.sc.b) := by
    calc ∑ z ∈ kindBC D p, wPl D j z ≤ ∑ _z ∈ kindBC D p, 5 * L.sc.b :=
          Finset.sum_le_sum fun z hz => (hw z hz).2
      _ = ((kindBC D p).card : ℝ) * (5 * L.sc.b) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D.R.f : ℝ) * (5 * L.sc.b) :=
          mul_le_mul_of_nonneg_right (card_kindBC_le p) (by linarith)
  have h2 := ii_real (Real.log p) ce.c6 (∑ z ∈ kindBC D p, wPl D j z) p (D.R.f : ℝ) L.sc.b hlp0.le hp0 hs0 hs
  have h8 : 1 ≤ 8 * (D.R.n : ℝ) * Nm D * L.sc.a := by
    have : 1 ≤ (D.R.n : ℝ) * Nm D * L.sc.a :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn1 hNm1) ha1
    linarith
  have hl8 : 0 ≤ Real.log (8 * (D.R.n : ℝ) * Nm D * L.sc.a) := Real.log_nonneg h8
  have hNa : 0 ≤ Nm D * L.sc.a := mul_nonneg (by linarith) (a_pos L).le
  have hnP0 : (0 : ℝ) ≤ (nP D p : ℝ) := Nat.cast_nonneg _
  have hY0 : 0 ≤ 4 * (nP D p : ℝ) * Nm D * L.sc.a := by
    have : 4 * (nP D p : ℝ) * Nm D * L.sc.a = 4 * (nP D p : ℝ) * (Nm D * L.sc.a) := by ring
    rw [this]; positivity
  have hYle : 4 * (nP D p : ℝ) * Nm D * L.sc.a ≤ 8 * (D.R.n : ℝ) * Nm D * L.sc.a := by
    have hn := nP_le_nW (D := D) p
    have e1 : 4 * (nP D p : ℝ) * Nm D * L.sc.a = (4 * (nP D p : ℝ)) * (Nm D * L.sc.a) := by ring
    have e2 : 8 * (D.R.n : ℝ) * Nm D * L.sc.a = (8 * (D.R.n : ℝ)) * (Nm D * L.sc.a) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by linarith) hNa
  have hY : Real.log (4 * (nP D p : ℝ) * Nm D * L.sc.a) ≤ Real.log (8 * (D.R.n : ℝ) * Nm D * L.sc.a) := by
    rcases eq_or_lt_of_le hY0 with h | h
    · rw [← h, Real.log_zero]; exact hl8
    · exact Real.log_le_log h hYle
  have hpX' : Real.log p ≤ Real.log (L.sc.X'' D.R.n) := Real.log_le_log hp0 hpX
  have h3 := iii_real ((kindBC D p).card : ℝ) (D.R.N (j - 1) : ℝ) (D.R.N j : ℝ) (D.R.f : ℝ) (Nm D)
    (Real.log (4 * (nP D p : ℝ) * Nm D * L.sc.a)) (Real.log p) (Real.log (8 * (D.R.n : ℝ) * Nm D * L.sc.a))
    (Real.log (L.sc.X'' D.R.n)) (card_kindBC_le p) (Nat.cast_nonneg _) (N_le_Nm (j - 1) (by omega))
    (N_le_Nm j hjm) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hY hpX' (by linarith)
  have h4 := iv_real K.dl1 K.dl2 ((kindBC D p).card : ℝ) ((topsBC D p).card : ℝ) (D.R.f : ℝ) (Nm D)
    (Real.log (2 * L.sc.a)) (Real.log p) (card_kindBC_le p) (card_topsBC_le p) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Real.log_nonneg (by linarith)) hlp2
  have hfin : c1 ce * (D.R.f : ℝ) * L.sc.b * (Real.log p / p) + (D.R.f : ℝ) * Rt L K =
      12 * (D.R.f : ℝ) * L.sc.b * (Real.log p / p) + 5 * |ce.c6| * (D.R.f : ℝ) * L.sc.b * (Real.log p / p) +
      (D.R.f : ℝ) * (Nm D ^ 2 * (Real.log (8 * (D.R.n : ℝ) * Nm D * L.sc.a) +
        Real.log (L.sc.X'' D.R.n))) +
      (D.R.f : ℝ) * (|K.dl1| * Nm D ^ 2 * Real.log (2 * L.sc.a) + 2 * |K.dl2| * Real.log (2 * L.sc.a) ^ 2) := by
    unfold c1 Rt; ring
  rw [hdec, hfin]
  exact add_le_add (add_le_add (add_le_add h1 h2) h3) h4
end PI.SzEatI.W
