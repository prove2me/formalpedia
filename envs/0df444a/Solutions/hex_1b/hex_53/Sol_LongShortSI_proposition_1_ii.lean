-- Prove2me | solution 1 for LongShortSI.proposition_1_ii
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T21:27:44.748514+00:00
-- url     : https://prove2.me/submissions/7ca393a3-0d03-40e5-b19a-6b36d6450e11

import Mathlib
import Definitions.hex_26.hex_77.Def_LongShortSI_Model
import Definitions.hex_ec.hex_97.Def_LongShortSI_ClosedForms
import Theorems.hex_eb.hex_fe.Thm_LongShortSI_lemma_EC_1
import Theorems.hex_aa.hex_38.Thm_LongShortSI_lemma_EC_2
import Theorems.hex_c3.hex_e1.Thm_LongShortSI_ssi_threshold

open scoped NNReal
open LongShortSI

namespace LongShortSI.Prop1iiAux

/-! ### 1. Basic algebraic positivity and closed-form helpers -/

def mb (d : ℝ) : ℝ := 30 - d * (9 + d * (3 - d))
def nb (d : ℝ) : ℝ := 30 - d * (9 + d)

lemma D_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < D d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : D d = 102 * (1 - d) ^ 4 + 327 * d * (1 - d) ^ 3 + 378 * d ^ 2 * (1 - d) ^ 2 +
      191 * d ^ 3 * (1 - d) + 36 * d ^ 4 := by unfold D; ring
  rw [hB]; positivity

lemma mb_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < mb d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : mb d = 30 * (1 - d) ^ 3 + 81 * d * (1 - d) ^ 2 + 69 * d ^ 2 * (1 - d) +
      19 * d ^ 3 := by unfold mb; ring
  rw [hB]; positivity

lemma nb_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < nb d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : nb d = 30 * (1 - d) ^ 2 + 51 * d * (1 - d) + 20 * d ^ 2 := by unfold nb; ring
  rw [hB]; positivity

lemma hSSNI_pos {a d : ℝ} (ha : 0 < a) (_hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < hSSNI a d := by
  have h1m : 0 < 1 - d := by linarith
  have h2m : 0 < 2 - d := by linarith
  unfold hSSNI; positivity

lemma hbarSS_pos {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < hbarSS a d := by
  have h1 : 0 < 1 - d := by linarith
  have h2 : 0 < 2 - d := by linarith
  have hnb := nb_pos hd0 hd1
  have hmb := mb_pos hd0 hd1
  unfold hbarSS
  rw [show (30 - d * (9 + d)) = nb d from rfl, show (30 - d * (9 + d * (3 - d))) = mb d from rfl]
  positivity

lemma w1SSI_at_zero (a d : ℝ) :
    w1SSI a d 0 = 2 * a * (3 - d) ^ 2 * (3 + d) * (1 - d) / D d := by
  unfold w1SSI; ring

lemma w1SSI_at_hbarSS (a d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    w1SSI a d (hbarSS a d) = a * (1 - d) * (30 - 9 * d - 4 * d ^ 2 + d ^ 3) / ((2 - d) * mb d) := by
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  have hmb : mb d ≠ 0 := (mb_pos hd0 hd1).ne'
  have h2m : 2 - d ≠ 0 := by linarith
  unfold w1SSI hbarSS
  rw [show (30 - d * (9 + d * (3 - d))) = mb d from rfl]
  field_simp; unfold D mb; ring

lemma linear_in_interval {f : ℝ → ℝ} {c0 c1 x0 x1 x : ℝ}
    (hf : ∀ t, f t = c0 + c1 * t) (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (h01 : x0 < x1) :
    min (f x0) (f x1) ≤ f x ∧ f x ≤ max (f x0) (f x1) := by
  set t := (x - x0) / (x1 - x0)
  have hgap : 0 < x1 - x0 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hgap.le
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one hgap).mpr (by linarith); linarith
  have hfx : f x = (1 - t) * f x0 + t * f x1 := by
    rw [hf x, hf x0, hf x1]; simp only [t]; field_simp [hgap.ne']; ring
  rw [hfx]
  exact ⟨by nlinarith [min_le_left (f x0) (f x1), min_le_right (f x0) (f x1)],
         by nlinarith [le_max_left (f x0) (f x1), le_max_right (f x0) (f x1)]⟩

lemma w1SSI_pos_and_lt {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh0 : 0 ≤ h) (hhb : h ≤ hbarSS a d) :
    0 < w1SSI a d h ∧ w1SSI a d h < a * (1 - d) := by
  have hD := D_pos hd0 hd1
  have hmb := mb_pos hd0 hd1
  have hhb_pos := hbarSS_pos ha hd0 hd1
  have h1m : 0 < 1 - d := by linarith
  have h2m : 0 < 2 - d := by linarith
  have h3m : 0 < 3 - d := by linarith
  have h3p : 0 < 3 + d := by linarith
  have hlin := linear_in_interval (f := w1SSI a d)
    (c0 := 2 * a * (3 - d) ^ 2 * (3 + d) * (1 - d) / D d)
    (c1 := -(2 - d) * (6 - 9 * d + d ^ 3) / D d)
    (fun t => by unfold w1SSI; ring) hh0 hhb hhb_pos
  have hw0_pos : 0 < w1SSI a d 0 := by rw [w1SSI_at_zero]; positivity
  have hwhb_pos : 0 < w1SSI a d (hbarSS a d) := by
    rw [w1SSI_at_hbarSS a d hd0 hd1]
    have hq : 30 - 9 * d - 4 * d ^ 2 + d ^ 3 =
        30 * (1 - d) ^ 3 + 81 * d * (1 - d) ^ 2 + 68 * d ^ 2 * (1 - d) + 18 * d ^ 3 := by ring
    rw [hq]; positivity
  have hw0_lt : w1SSI a d 0 < a * (1 - d) := by
    rw [w1SSI_at_zero, div_lt_iff₀ hD]
    have hB : a * (1 - d) * D d - 2 * a * (3 - d) ^ 2 * (3 + d) * (1 - d) =
        a * (1 - d) * (48 * (1 - d) ^ 4 + 129 * d * (1 - d) ^ 3 + 114 * d ^ 2 * (1 - d) ^ 2 +
          39 * d ^ 3 * (1 - d) + 4 * d ^ 4) := by unfold D; ring
    linarith [show 0 < a * (1 - d) * D d - 2 * a * (3 - d) ^ 2 * (3 + d) * (1 - d) by rw [hB]; positivity]
  have hwhb_lt : w1SSI a d (hbarSS a d) < a * (1 - d) := by
    rw [w1SSI_at_hbarSS a d hd0 hd1, div_lt_iff₀ (by positivity)]
    have hB : a * (1 - d) * ((2 - d) * mb d) - a * (1 - d) * (30 - 9 * d - 4 * d ^ 2 + d ^ 3) =
        a * (1 - d) * (30 * (1 - d) ^ 4 + 81 * d * (1 - d) ^ 3 + 70 * d ^ 2 * (1 - d) ^ 2 +
          21 * d ^ 3 * (1 - d) + d ^ 4) := by unfold mb; ring
    linarith [show 0 < a * (1 - d) * ((2 - d) * mb d) - a * (1 - d) * (30 - 9 * d - 4 * d ^ 2 + d ^ 3) by
      rw [hB]; positivity]
  exact ⟨lt_of_lt_of_le (lt_min hw0_pos hwhb_pos) hlin.1,
    lt_of_le_of_lt hlin.2 (max_lt hw0_lt hwhb_lt)⟩

/-! ### 2. Canonical period-2 continuation and Nuclear Upper Bound -/

noncomputable def q2Star (a d : ℝ) (I : Product → ℝ) : Product → ℝ := q2EC2 a d I (wEC4 a d I)
noncomputable def R2Star (a d : ℝ) (I : Product → ℝ) : ℝ := resellerProfit2 a d I (wEC4 a d I) (q2Star a d I)
noncomputable def pi2Star (a d : ℝ) (I : Product → ℝ) (i : Product) : ℝ := wEC4 a d I i * q2Star a d I i
noncomputable def R4 (a d IA IB : ℝ) : ℝ := (a - IA - d * IB) * IA + (a - IB - d * IA) * IB
noncomputable def q1Lin (a d Ii Ij : ℝ) : ℝ := 2 * (Ibar a d Ij - Ii) / (4 - d ^ 2)
noncomputable def R1Quad (a d IA IB : ℝ) : ℝ :=
  R4 a d IA IB + q1Lin a d IA IB ^ 2 + q1Lin a d IB IA ^ 2 + 2 * d * q1Lin a d IA IB * q1Lin a d IB IA

lemma pair_wEC4 (a d : ℝ) (I : Product → ℝ) : pair (wEC4 a d I .A) (wEC4 a d I .B) = wEC4 a d I := by
  funext i; cases i <;> rfl

lemma stage2_resp2_eq {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    {resp2 : (Product → ℝ) → (Product → ℝ) → (Product → ℝ)} (h2b : Stage2bOptimal a d resp2)
    {I w2 : Product → ℝ} (hI : Nonneg I) (hw2 : Nonneg w2) :
    resp2 I w2 = q2EC2 a d I w2 := by
  have h1 := lemma_EC_1 a d ha hd0 hd1 I w2 hI hw2
  have hopt := h2b I hI w2 hw2
  exact h1.2.2 _ hopt.1 (le_antisymm (h1.2.1 _ hopt.1) (hopt.2 _ h1.1))

lemma stage2_outcome_eq {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    {resp2 : (Product → ℝ) → (Product → ℝ) → (Product → ℝ)}
    {price2 : (Product → ℝ) → ℝ≥0 × ℝ≥0}
    (h2b : Stage2bOptimal a d resp2) (h2a : Stage2aNash resp2 price2)
    {I : Product → ℝ} (hI : Nonneg I) :
    resp2 I (price2Fun price2 I) = q2Star a d I ∧
    (∀ i, price2Fun price2 I i * resp2 I (price2Fun price2 I) i = pi2Star a d I i) ∧
    resellerProfit2 a d I (price2Fun price2 I) (resp2 I (price2Fun price2 I)) = R2Star a d I := by
  have h2 := lemma_EC_2 a d ha hd0 hd1 resp2 h2b
  by_cases hex : ∃ i, I i < a / (2 * (1 + d))
  · have hspec := h2.2.2 I hI hex
    have hwA : 0 ≤ wEC4 a d I .A := hspec.1
    have hwB : 0 ≤ wEC4 a d I .B := hspec.2.1
    have hneq := hspec.2.2.2 (price2 I).1 (price2 I).2 (h2a I hI)
    have hw_nn : Nonneg (wEC4 a d I) := fun i => by cases i <;> assumption
    have hq_eq : resp2 I (price2Fun price2 I) = q2Star a d I := by
      change resp2 I (pair ((price2 I).1 : ℝ) ((price2 I).2 : ℝ)) = q2EC2 a d I (wEC4 a d I)
      rw [hneq.1, pair_wEC4, stage2_resp2_eq ha hd0 hd1 h2b hI hw_nn]
    have hpay : ∀ i, price2Fun price2 I i * resp2 I (price2Fun price2 I) i = pi2Star a d I i := by
      intro i
      have hp := hneq.2 i
      unfold stage2Payoff at hp
      have hpair : pair (((wEC4 a d I .A).toNNReal : ℝ)) (((wEC4 a d I .B).toNNReal : ℝ)) = wEC4 a d I := by
        rw [Real.coe_toNNReal _ hwA, Real.coe_toNNReal _ hwB, pair_wEC4]
      rw [hpair, stage2_resp2_eq ha hd0 hd1 h2b hI hw_nn] at hp
      exact hp
    refine ⟨hq_eq, hpay, ?_⟩
    unfold R2Star resellerProfit2; rw [hpay .A, hpay .B, hq_eq]; rfl
  · push Not at hex
    have hzero := h2.2.1 I hI hex
    have hp_nn : Nonneg (price2Fun price2 I) := fun i => by cases i <;> exact NNReal.coe_nonneg _
    have hw_zero : ∀ i, wEC4 a d I i = 0 := by
      intro i
      have hIb : Ibar a d (I i.other) ≤ I i := by
        have h1 := h2.1.1; unfold Ibar at h1 ⊢
        have := hex i; have := hex i.other; nlinarith
      unfold wEC4
      rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]),
        if_neg (fun h => by linarith [h.1])]
    have hw_nn : Nonneg (wEC4 a d I) := fun i => by rw [hw_zero i]
    have hq1 : ∀ i, resp2 I (price2Fun price2 I) i = 0 := hzero _ hp_nn
    have hq2 : ∀ i, q2Star a d I i = 0 := fun i => by
      have := hzero (wEC4 a d I) hw_nn i
      rwa [stage2_resp2_eq ha hd0 hd1 h2b hI hw_nn] at this
    have hq_eq : resp2 I (price2Fun price2 I) = q2Star a d I := funext fun i => by rw [hq1 i, hq2 i]
    have hpay : ∀ i, price2Fun price2 I i * resp2 I (price2Fun price2 I) i = pi2Star a d I i := fun i => by
      unfold pi2Star; rw [hq1 i, hq2 i, mul_zero, mul_zero]
    refine ⟨hq_eq, hpay, ?_⟩
    unfold R2Star resellerProfit2; rw [hpay .A, hpay .B, hq_eq]; rfl

lemma Ibar_lt_half {a d x y : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hx : x < Ibar a d y) (hy : Ibar a d x ≤ y) :
    2 * (1 + d) * x < a := by
  have h1p : 0 < 1 + d := by linarith
  have h2p : 0 < 2 + d := by linarith
  unfold Ibar at hx hy
  have h4 : 4 * x + 2 * d * y < a * (2 + d) / (1 + d) := by linarith
  have h5 : a * (2 + d) / (1 + d) ≤ 4 * y + 2 * d * x := by linarith
  have hxy : x < y := by nlinarith
  have hcomb : (2 + d) * (2 * x) < (2 + d) * (a / (1 + d)) := by
    have h1 : (4 + 2 * d) * x < a * (2 + d) / (1 + d) := by nlinarith
    calc (2 + d) * (2 * x) = (4 + 2 * d) * x := by ring
      _ < a * (2 + d) / (1 + d) := h1
      _ = (2 + d) * (a / (1 + d)) := by ring
  have hxlt : 2 * x < a / (1 + d) := by nlinarith
  linarith [(lt_div_iff₀ h1p).mp hxlt]

lemma Ibar_le_Ihat_of_lt {a d x : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hx : 2 * (1 + d) * x < a) :
    Ibar a d x ≤ Ihat a d x ∧ (0 < d → Ibar a d x < Ihat a d x) := by
  have h1p : 0 < 1 + d := by linarith
  have h2d2 : 0 < 2 - d ^ 2 := by nlinarith
  have hdiff : Ihat a d x - Ibar a d x = d ^ 3 * (a - 2 * (1 + d) * x) / (4 * (1 + d) * (2 - d ^ 2)) := by
    unfold Ihat Ibar; field_simp [h1p.ne', h2d2.ne']; ring
  have hpos : 0 < a - 2 * (1 + d) * x := by linarith
  constructor
  · have : 0 ≤ d ^ 3 * (a - 2 * (1 + d) * x) / (4 * (1 + d) * (2 - d ^ 2)) := by positivity
    linarith
  · intro hdpos
    have : 0 < d ^ 3 * (a - 2 * (1 + d) * x) / (4 * (1 + d) * (2 - d ^ 2)) := by positivity
    linarith

lemma reg2_qA_pos {a d x y : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hx : x < Ibar a d y) (hbar : Ibar a d x ≤ y) (hhat : y < Ihat a d x) :
    0 < d ∧ 0 < a - 2 * d * x - 2 * y := by
  have hdpos : 0 < d := by
    rcases eq_or_lt_of_le hd0 with rfl | hp
    · unfold Ibar at hbar; unfold Ihat at hhat; linarith
    · exact hp
  have hxlt := Ibar_lt_half hd0 hd1 hx hbar
  have h2d2 : 0 < 2 - d ^ 2 := by nlinarith
  have hhat' : 2 * (2 - d ^ 2) * y < a * (2 - d) - 2 * d * x := by
    unfold Ihat at hhat; linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (2 - d ^ 2))).mp hhat]
  have hid : 2 * (2 - d ^ 2) * (a - 2 * d * x - 2 * y) =
      2 * (a * (2 - d) - 2 * d * x - 2 * (2 - d ^ 2) * y) + 2 * d * (1 - d) * (a - 2 * (1 + d) * x) := by ring
  have h1 : 0 < 2 * (a * (2 - d) - 2 * d * x - 2 * (2 - d ^ 2) * y) := by linarith
  have h1m : 0 < 1 - d := by linarith
  have hposa : 0 < a - 2 * (1 + d) * x := by linarith
  have h2 : 0 < 2 * d * (1 - d) * (a - 2 * (1 + d) * x) := by positivity
  exact ⟨hdpos, by nlinarith⟩

lemma eval_wEC4_q2Star (a : ℝ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (I : Product → ℝ) (i : Product) :
    (I i < Ibar a d (I i.other) ∧ I i.other < Ibar a d (I i) →
      wEC4 a d I i = 2 * (1 - d ^ 2) * q1Lin a d (I i) (I i.other) ∧
      q2Star a d I i = q1Lin a d (I i) (I i.other)) ∧
    (I i < Ibar a d (I i.other) ∧ Ibar a d (I i) ≤ I i.other ∧ I i.other < Ihat a d (I i) →
      0 < d ∧
      wEC4 a d I i = (1 - d) * (2 * (1 + d) * I i.other - a) / d ∧
      q2Star a d I i = (a - 2 * d * I i - 2 * I i.other) / (2 * d) ∧
      wEC4 a d I i.other = 0 ∧ q2Star a d I i.other = 0) ∧
    (I i < Ibar a d (I i.other) ∧ Ihat a d (I i) ≤ I i.other ∧ 2 * d * I i.other < a - 2 * I i →
      Ibar a d (I i) ≤ I i.other ∧
      wEC4 a d I i = (a - 2 * (I i + d * I i.other)) / 2 ∧
      q2Star a d I i = (a - 2 * (I i + d * I i.other)) / 4 ∧
      wEC4 a d I i.other = 0 ∧ q2Star a d I i.other = 0) ∧
    (Ibar a d (I i.other) ≤ I i ∧ Ibar a d (I i) ≤ I i.other →
      wEC4 a d I i = 0 ∧ q2Star a d I i = 0) ∧
    (I i < Ibar a d (I i.other) ∧ Ihat a d (I i) ≤ I i.other ∧ a - 2 * I i ≤ 2 * d * I i.other →
      wEC4 a d I i = 0 ∧ q2Star a d I i = 0 ∧ wEC4 a d I i.other = 0 ∧ q2Star a d I i.other = 0) := by
  have h1m : 0 < 1 - d := by linarith
  have h1p : 0 < 1 + d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h2d2 : 0 < 2 - d ^ 2 := by nlinarith
  have hoth : i.other.other = i := by cases i <;> rfl
  have hbar_le_hat : ∀ {x y}, x < Ibar a d y → Ihat a d x ≤ y → Ibar a d x ≤ y := fun {x y} h1 h2 => by
    by_contra hlt; push Not at hlt
    have hhat_lt : Ihat a d x < Ibar a d x := lt_of_le_of_lt h2 hlt
    have hdiff : Ihat a d x - Ibar a d x = d ^ 3 * (a - 2 * (1 + d) * x) / (4 * (1 + d) * (2 - d ^ 2)) := by
      unfold Ihat Ibar; field_simp [h1p.ne', h2d2.ne']; ring
    have hx_ge : a < 2 * (1 + d) * x := by
      by_contra hle; push Not at hle
      have hnn : 0 ≤ a - 2 * (1 + d) * x := by linarith
      have : 0 ≤ d ^ 3 * (a - 2 * (1 + d) * x) / (4 * (1 + d) * (2 - d ^ 2)) := by positivity
      linarith
    unfold Ibar at h1; unfold Ihat at h2
    have h4 : 4 * x + 2 * d * y < a * (2 + d) / (1 + d) := by linarith
    have hy' : a * (2 - d) - 2 * d * x ≤ 2 * (2 - d ^ 2) * y := by
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (2 - d ^ 2))).mp h2]
    have hcomb : (4 - 3 * d ^ 2) * (2 * (1 + d) * x - a) =
        (1 + d) * (2 - d ^ 2) * (4 * x + 2 * d * y - a * (2 + d) / (1 + d)) +
        d * (1 + d) * (a * (2 - d) - 2 * d * x - 2 * (2 - d ^ 2) * y) := by
      field_simp [h1p.ne']; ring
    have hterm1 : (1 + d) * (2 - d ^ 2) * (4 * x + 2 * d * y - a * (2 + d) / (1 + d)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    have hterm2 : d * (1 + d) * (a * (2 - d) - 2 * d * x - 2 * (2 - d ^ 2) * y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h43 : 0 < 4 - 3 * d ^ 2 := by nlinarith
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    have hwi : wEC4 a d I i = 2 * (1 - d ^ 2) * q1Lin a d (I i) (I i.other) := by
      unfold wEC4 q1Lin Ibar; rw [if_pos ⟨h1, h2⟩]; field_simp [h1p.ne', h4d2.ne']; ring
    have hwj : wEC4 a d I i.other = 2 * (1 - d ^ 2) * q1Lin a d (I i.other) (I i) := by
      unfold wEC4 q1Lin Ibar; rw [hoth, if_pos ⟨h2, h1⟩]; field_simp [h1p.ne', h4d2.ne']; ring
    have hwb1 : wEC4 a d I i ≤ wbar2 a d (I i) (wEC4 a d I i.other) := by
      rw [hwi, hwj]; unfold wbar2 q1Lin
      have hid : a * (1 - d) - 2 * (1 - d ^ 2) * I i + d * (2 * (1 - d ^ 2) * (2 * (Ibar a d (I i) - I i.other) / (4 - d ^ 2))) -
          2 * (1 - d ^ 2) * (2 * (Ibar a d (I i.other) - I i) / (4 - d ^ 2)) =
          4 * (1 - d ^ 2) * (Ibar a d (I i.other) - I i) / (4 - d ^ 2) := by
        unfold Ibar; field_simp [h1p.ne', h4d2.ne']; ring
      have : 0 < 4 * (1 - d ^ 2) * (Ibar a d (I i.other) - I i) / (4 - d ^ 2) := by
        have hgap : 0 < Ibar a d (I i.other) - I i := by linarith
        positivity
      linarith
    have hwb2 : wEC4 a d I i.other ≤ wbar2 a d (I i.other) (wEC4 a d I i) := by
      rw [hwi, hwj]; unfold wbar2 q1Lin
      have hid : a * (1 - d) - 2 * (1 - d ^ 2) * I i.other + d * (2 * (1 - d ^ 2) * (2 * (Ibar a d (I i.other) - I i) / (4 - d ^ 2))) -
          2 * (1 - d ^ 2) * (2 * (Ibar a d (I i) - I i.other) / (4 - d ^ 2)) =
          4 * (1 - d ^ 2) * (Ibar a d (I i) - I i.other) / (4 - d ^ 2) := by
        unfold Ibar; field_simp [h1p.ne', h4d2.ne']; ring
      have : 0 < 4 * (1 - d ^ 2) * (Ibar a d (I i) - I i.other) / (4 - d ^ 2) := by
        have hgap : 0 < Ibar a d (I i) - I i.other := by linarith
        positivity
      linarith
    refine ⟨hwi, ?_⟩
    unfold q2Star q2EC2; rw [if_pos ⟨hwb1, hwb2⟩, hwi, hwj]
    unfold q1Lin Ibar; field_simp [h1p.ne', h1d2.ne', h4d2.ne']; ring
  · rintro ⟨h1, h2, h3⟩
    rcases reg2_qA_pos hd0 hd1 h1 h2 h3 with ⟨hdpos, hqpos⟩
    have hwi : wEC4 a d I i = (1 - d) * (2 * (1 + d) * I i.other - a) / d := by
      unfold wEC4; rw [if_neg (fun h => by linarith [h.2]), if_pos ⟨h1, h2, h3⟩]
    have hwj : wEC4 a d I i.other = 0 := by
      unfold wEC4; rw [hoth]
      rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]),
        if_neg (fun h => by linarith [h.1])]
    have hwbj : wbar2 a d (I i.other) (wEC4 a d I i) = 0 := by
      rw [hwi]; unfold wbar2; field_simp [hdpos.ne']; ring
    have hwbi : wEC4 a d I i ≤ wbar2 a d (I i) (wEC4 a d I i.other) := by
      rw [hwi, hwj]; unfold wbar2
      have : a * (1 - d) - 2 * (1 - d ^ 2) * I i + d * 0 - (1 - d) * (2 * (1 + d) * I i.other - a) / d =
          (1 - d ^ 2) * (a - 2 * d * I i - 2 * I i.other) / d := by field_simp [hdpos.ne']; ring
      have : 0 < (1 - d ^ 2) * (a - 2 * d * I i - 2 * I i.other) / d := by positivity
      linarith
    refine ⟨hdpos, hwi, ?_, hwj, ?_⟩
    · unfold q2Star q2EC2; rw [if_pos ⟨hwbi, by rw [hwj, hwbj]⟩, hwi, hwj]
      field_simp [hdpos.ne', h1d2.ne']; ring
    · unfold q2Star q2EC2; rw [hoth, if_pos ⟨by rw [hwj, hwbj], hwbi⟩, hwi, hwj]
      field_simp [hdpos.ne', h1d2.ne']; ring
  · rintro ⟨h1, h2, h3⟩
    have hbar : Ibar a d (I i) ≤ I i.other := hbar_le_hat h1 h2
    have hwi : wEC4 a d I i = (a - 2 * (I i + d * I i.other)) / 2 := by
      unfold wEC4
      rw [if_neg (fun h => by linarith [h.2]), if_neg (fun h => by linarith [h.2.2]), if_pos ⟨h1, h2, h3⟩]
    have hwj : wEC4 a d I i.other = 0 := by
      unfold wEC4; rw [hoth]
      rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]),
        if_neg (fun h => by linarith [h.1])]
    have hhat' : a * (2 - d) - 2 * d * I i ≤ 2 * (2 - d ^ 2) * I i.other := by
      unfold Ihat at h2; linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (2 - d ^ 2))).mp h2]
    have hwbj_le : wbar2 a d (I i.other) (wEC4 a d I i) ≤ 0 := by
      rw [hwi]; unfold wbar2
      have : a * (1 - d) - 2 * (1 - d ^ 2) * I i.other + d * ((a - 2 * (I i + d * I i.other)) / 2) =
          (a * (2 - d) - 2 * d * I i - 2 * (2 - d ^ 2) * I i.other) / 2 := by ring
      linarith
    have hwbi : wEC4 a d I i ≤ wbar2 a d (I i) (wEC4 a d I i.other) := by
      rw [hwi, hwj]; unfold wbar2 at hwbj_le ⊢
      have hid : a * (1 - d) - 2 * (1 - d ^ 2) * I i + d * 0 - (a - 2 * (I i + d * I i.other)) / 2 =
          (1 - d ^ 2) * (a - 2 * (I i + d * I i.other)) / 2 -
          d * (a * (1 - d) - 2 * (1 - d ^ 2) * I i.other + d * ((a - 2 * (I i + d * I i.other)) / 2)) := by ring
      have hpos1 : 0 < (1 - d ^ 2) * (a - 2 * (I i + d * I i.other)) / 2 := by
        have hgap : 0 < a - 2 * (I i + d * I i.other) := by linarith
        positivity
      have hnp : d * (a * (1 - d) - 2 * (1 - d ^ 2) * I i.other + d * ((a - 2 * (I i + d * I i.other)) / 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hd0 (by rw [hwi] at hwbj_le; exact hwbj_le)
      linarith
    refine ⟨hbar, hwi, ?_, hwj, ?_⟩
    · unfold q2Star q2EC2
      by_cases hlt : wbar2 a d (I i.other) (wEC4 a d I i) < 0
      · rw [if_neg (fun h => by rw [hwj] at h; linarith [h.2]),
          if_pos ⟨by rw [hwi]; unfold what2; linarith, by rw [hwj]; exact hlt⟩, hwi]; ring
      · have hwbj0 : wbar2 a d (I i.other) (wEC4 a d I i) = 0 := le_antisymm hwbj_le (not_lt.mp hlt)
        rw [if_pos ⟨hwbi, by rw [hwj, hwbj0]⟩, hwi, hwj]
        rw [hwi] at hwbj0; unfold wbar2 at hwbj0
        have hmul : (a * (1 - d) - 2 * (1 - d ^ 2) * I i - (a - 2 * (I i + d * I i.other)) / 2 + d * 0) * 4 =
            (a - 2 * (I i + d * I i.other)) * (2 * (1 - d ^ 2)) := by
          linear_combination -4 * d * hwbj0
        field_simp [h1d2.ne']
        linarith
    · unfold q2Star q2EC2; rw [hoth]
      by_cases hlt : wbar2 a d (I i.other) (wEC4 a d I i) < 0
      · rw [if_neg (fun h => by rw [hwj] at h; linarith [h.1]), if_neg (fun h => by linarith [h.2])]
      · have hwbj0 : wbar2 a d (I i.other) (wEC4 a d I i) = 0 := le_antisymm hwbj_le (not_lt.mp hlt)
        rw [if_pos ⟨by rw [hwj, hwbj0], hwbi⟩, hwj]
        unfold wbar2 at hwbj0
        have : a * (1 - d) - 2 * (1 - d ^ 2) * I i.other - 0 + d * wEC4 a d I i = 0 := by linarith
        rw [this, zero_div]
  · rintro ⟨h1, h2⟩
    have hwi : wEC4 a d I i = 0 := by
      unfold wEC4; rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]),
        if_neg (fun h => by linarith [h.1])]
    have hwj : wEC4 a d I i.other = 0 := by
      unfold wEC4; rw [hoth, if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]),
        if_neg (fun h => by linarith [h.1])]
    have hsum_le : a - 2 * (I i + d * I i.other) ≤ 0 := by
      unfold Ibar at h1 h2
      have h4i : a * (2 + d) / (1 + d) ≤ 4 * I i + 2 * d * I i.other := by linarith
      have h4j : a * (2 + d) / (1 + d) ≤ 4 * I i.other + 2 * d * I i := by linarith
      have hid : (4 - d ^ 2) * (2 * (I i + d * I i.other)) =
          (2 - d ^ 2) * (4 * I i + 2 * d * I i.other) + d * (4 * I i.other + 2 * d * I i) := by ring
      have hid2 : (2 - d ^ 2) * (a * (2 + d) / (1 + d)) + d * (a * (2 + d) / (1 + d)) =
          (4 - d ^ 2) * a := by field_simp [h1p.ne']; ring
      have hmul : (4 - d ^ 2) * a ≤ (4 - d ^ 2) * (2 * (I i + d * I i.other)) := by
        have := mul_le_mul_of_nonneg_left h4i h2d2.le
        have := mul_le_mul_of_nonneg_left h4j hd0
        linarith
      nlinarith
    refine ⟨hwi, ?_⟩
    unfold q2Star q2EC2; rw [hwi, hwj]; unfold wbar2 what2
    by_cases hc : 0 ≤ a * (1 - d) - 2 * (1 - d ^ 2) * I i + d * 0 ∧
        0 ≤ a * (1 - d) - 2 * (1 - d ^ 2) * I i.other + d * 0
    · have hcomb : (a * (1 - d) - 2 * (1 - d ^ 2) * I i) + d * (a * (1 - d) - 2 * (1 - d ^ 2) * I i.other) =
          (1 - d ^ 2) * (a - 2 * (I i + d * I i.other)) := by ring
      have h0 : a * (1 - d) - 2 * (1 - d ^ 2) * I i = 0 := by nlinarith
      rw [if_pos hc]; simp only [mul_zero, add_zero, sub_zero, h0, zero_div]
    · rw [if_neg hc]
      by_cases hc2 : 0 ≤ a - 2 * (I i + d * I i.other) ∧
          a * (1 - d) - 2 * (1 - d ^ 2) * I i.other + d * 0 < 0
      · rw [if_pos hc2]; linarith
      · rw [if_neg hc2]
  · rintro ⟨h1, h2, h3⟩
    have hbar : Ibar a d (I i) ≤ I i.other := hbar_le_hat h1 h2
    have hwi : wEC4 a d I i = 0 := by
      unfold wEC4
      rw [if_neg (fun h => by linarith [h.2]), if_neg (fun h => by linarith [h.2.2]),
        if_neg (fun h => by linarith [h.2.2])]
    have hwj : wEC4 a d I i.other = 0 := by
      unfold wEC4; rw [hoth]
      rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]),
        if_neg (fun h => by linarith [h.1])]
    have hgt : I i < I i.other := by unfold Ibar at h1 hbar; nlinarith
    have hsum1 : a - 2 * (I i + d * I i.other) ≤ 0 := by linarith
    have hsum2 : a - 2 * (I i.other + d * I i) ≤ 0 := by nlinarith
    have hq_zero : ∀ (x y : ℝ), a - 2 * (x + d * y) ≤ 0 →
        (if (0 : ℝ) ≤ wbar2 a d x 0 ∧ 0 ≤ wbar2 a d y 0 then
          (a * (1 - d) - 2 * (1 - d ^ 2) * x - 0 + d * 0) / (2 * (1 - d ^ 2))
        else if 0 ≤ what2 a d x y ∧ wbar2 a d y 0 < 0 then (a - 0 - 2 * (x + d * y)) / 2 else 0) = 0 := by
      intro x y hle; unfold wbar2 what2
      by_cases hc : 0 ≤ a * (1 - d) - 2 * (1 - d ^ 2) * x + d * 0 ∧
          0 ≤ a * (1 - d) - 2 * (1 - d ^ 2) * y + d * 0
      · have hcomb : (a * (1 - d) - 2 * (1 - d ^ 2) * x) + d * (a * (1 - d) - 2 * (1 - d ^ 2) * y) =
            (1 - d ^ 2) * (a - 2 * (x + d * y)) := by ring
        have h0 : a * (1 - d) - 2 * (1 - d ^ 2) * x = 0 := by nlinarith
        rw [if_pos hc]; simp only [mul_zero, add_zero, sub_zero, h0, zero_div]
      · rw [if_neg hc]
        by_cases hc2 : 0 ≤ a - 2 * (x + d * y) ∧ a * (1 - d) - 2 * (1 - d ^ 2) * y + d * 0 < 0
        · rw [if_pos hc2]; linarith
        · rw [if_neg hc2]
    refine ⟨hwi, ?_, hwj, ?_⟩
    · unfold q2Star q2EC2; rw [hwi, hwj]; exact hq_zero (I i) (I i.other) hsum1
    · unfold q2Star q2EC2; rw [hoth, hwi, hwj]; exact hq_zero (I i.other) (I i) hsum2

lemma classify_inv (a d : ℝ) (I : Product → ℝ) :
    (I .A < Ibar a d (I .B) ∧ I .B < Ibar a d (I .A)) ∨
    (I .A < Ibar a d (I .B) ∧ Ibar a d (I .A) ≤ I .B ∧ I .B < Ihat a d (I .A)) ∨
    (I .A < Ibar a d (I .B) ∧ Ihat a d (I .A) ≤ I .B ∧ 2 * d * I .B < a - 2 * I .A) ∨
    (I .B < Ibar a d (I .A) ∧ Ibar a d (I .B) ≤ I .A ∧ I .A < Ihat a d (I .B)) ∨
    (I .B < Ibar a d (I .A) ∧ Ihat a d (I .B) ≤ I .A ∧ 2 * d * I .A < a - 2 * I .B) ∨
    ((Ibar a d (I .B) ≤ I .A ∧ Ibar a d (I .A) ≤ I .B) ∨
      (I .A < Ibar a d (I .B) ∧ Ihat a d (I .A) ≤ I .B ∧ a - 2 * I .A ≤ 2 * d * I .B) ∨
      (I .B < Ibar a d (I .A) ∧ Ihat a d (I .B) ≤ I .A ∧ a - 2 * I .B ≤ 2 * d * I .A)) := by
  by_cases hA : I .A < Ibar a d (I .B)
  · by_cases hB : I .B < Ibar a d (I .A)
    · exact Or.inl ⟨hA, hB⟩
    · by_cases hH : I .B < Ihat a d (I .A)
      · exact Or.inr (Or.inl ⟨hA, not_lt.mp hB, hH⟩)
      · by_cases hT : 2 * d * I .B < a - 2 * I .A
        · exact Or.inr (Or.inr (Or.inl ⟨hA, not_lt.mp hH, hT⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA, not_lt.mp hH, not_lt.mp hT⟩))))))
  · by_cases hB : I .B < Ibar a d (I .A)
    · by_cases hH : I .A < Ihat a d (I .B)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hB, not_lt.mp hA, hH⟩)))
      · by_cases hT : 2 * d * I .A < a - 2 * I .B
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hB, not_lt.mp hH, hT⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hB, not_lt.mp hH, not_lt.mp hT⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨not_lt.mp hA, not_lt.mp hB⟩)))))

lemma R2Star_eq_R4_add_quad (a : ℝ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (I : Product → ℝ) :
    R2Star a d I = R4 a d (I .A) (I .B) +
      q2Star a d I .A ^ 2 + q2Star a d I .B ^ 2 + 2 * d * q2Star a d I .A * q2Star a d I .B := by
  have hA := eval_wEC4_q2Star a hd0 hd1 I .A
  have hB := eval_wEC4_q2Star a hd0 hd1 I .B
  simp only [Product.other] at hA hB
  have h1p : 0 < 1 + d := by linarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  rcases classify_inv a d I with h | h | h | h | h | h
  · rcases hA.1 h with ⟨hwA, hqA⟩; rcases hB.1 ⟨h.2, h.1⟩ with ⟨hwB, hqB⟩
    unfold R2Star resellerProfit2 marketPrice R4; simp only [Product.other]
    rw [hwA, hwB, hqA, hqB]; unfold q1Lin Ibar; field_simp [h1p.ne', h4d2.ne']; ring
  · rcases hA.2.1 h with ⟨hdpos, hwA, hqA, hwB, hqB⟩
    unfold R2Star resellerProfit2 marketPrice R4; simp only [Product.other]
    rw [hwA, hwB, hqA, hqB]; field_simp [hdpos.ne']; ring
  · rcases hA.2.2.1 h with ⟨_, hwA, hqA, hwB, hqB⟩
    unfold R2Star resellerProfit2 marketPrice R4; simp only [Product.other]
    rw [hwA, hwB, hqA, hqB]; ring
  · rcases hB.2.1 h with ⟨hdpos, hwB, hqB, hwA, hqA⟩
    unfold R2Star resellerProfit2 marketPrice R4; simp only [Product.other]
    rw [hwA, hwB, hqA, hqB]; field_simp [hdpos.ne']; ring
  · rcases hB.2.2.1 h with ⟨_, hwB, hqB, hwA, hqA⟩
    unfold R2Star resellerProfit2 marketPrice R4; simp only [Product.other]
    rw [hwA, hwB, hqA, hqB]; ring
  · rcases h with h4 | h4A | h4B
    · rcases hA.2.2.2.1 h4 with ⟨hwA, hqA⟩; rcases hB.2.2.2.1 ⟨h4.2, h4.1⟩ with ⟨hwB, hqB⟩
      unfold R2Star resellerProfit2 marketPrice R4; simp only [Product.other]; rw [hwA, hwB, hqA, hqB]; ring
    · rcases hA.2.2.2.2 h4A with ⟨hwA, hqA, hwB, hqB⟩
      unfold R2Star resellerProfit2 marketPrice R4; simp only [Product.other]; rw [hwA, hwB, hqA, hqB]; ring
    · rcases hB.2.2.2.2 h4B with ⟨hwB, hqB, hwA, hqA⟩
      unfold R2Star resellerProfit2 marketPrice R4; simp only [Product.other]; rw [hwA, hwB, hqA, hqB]; ring

lemma reg2_quad_le {a d x y : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hx : x < Ibar a d y) (hbar : Ibar a d x ≤ y) (hhat : y < Ihat a d x) :
    ((a - 2 * d * x - 2 * y) / (2 * d)) ^ 2 ≤
      q1Lin a d x y ^ 2 + q1Lin a d y x ^ 2 + 2 * d * q1Lin a d x y * q1Lin a d y x := by
  rcases reg2_qA_pos hd0 hd1 hx hbar hhat with ⟨hdpos, hqpos⟩
  have h1p : 0 < 1 + d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  set v := Ibar a d y - x
  set u := y - Ibar a d x
  have hu : 0 ≤ u := by simp only [u]; linarith
  have hq2_uv : (a - 2 * d * x - 2 * y) / (2 * d) = (2 * d * v - 2 * (2 - d ^ 2) * u) / (d * (4 - d ^ 2)) := by
    simp only [u, v]; unfold Ibar; field_simp [hdpos.ne', h1p.ne', h4d2.ne']; ring
  have hdv : (2 - d ^ 2) * u ≤ d * v := by
    have hqnn : 0 < (2 * d * v - 2 * (2 - d ^ 2) * u) / (d * (4 - d ^ 2)) := by
      rw [← hq2_uv]; positivity
    have := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < d * (4 - d ^ 2))).mp hqnn
    linarith
  have hdiff : q1Lin a d x y ^ 2 + q1Lin a d y x ^ 2 + 2 * d * q1Lin a d x y * q1Lin a d y x -
      ((a - 2 * d * x - 2 * y) / (2 * d)) ^ 2 =
      4 * (1 - d ^ 2) * u * (4 * d * v - (4 - d ^ 2) * u) / (d ^ 2 * (4 - d ^ 2) ^ 2) := by
    rw [hq2_uv]
    have h1' : q1Lin a d x y = 2 * v / (4 - d ^ 2) := rfl
    have h2' : q1Lin a d y x = -2 * u / (4 - d ^ 2) := by unfold q1Lin; simp only [u]; ring
    rw [h1', h2']; field_simp [hdpos.ne', h4d2.ne']; ring
  have hfac : 0 ≤ 4 * d * v - (4 - d ^ 2) * u := by
    have : 0 < 4 - 3 * d ^ 2 := by nlinarith
    nlinarith
  have hnn : 0 ≤ 4 * (1 - d ^ 2) * u * (4 * d * v - (4 - d ^ 2) * u) / (d ^ 2 * (4 - d ^ 2) ^ 2) := by positivity
  linarith

lemma reg3_quad_le {a d x y : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    ((a - 2 * (x + d * y)) / 4) ^ 2 ≤
      q1Lin a d x y ^ 2 + q1Lin a d y x ^ 2 + 2 * d * q1Lin a d x y * q1Lin a d y x := by
  have h1p : 0 < 1 + d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  set v := Ibar a d y - x
  set u := y - Ibar a d x
  have hq3_uv : (a - 2 * (x + d * y)) / 4 = ((2 - d ^ 2) * v - d * u) / (4 - d ^ 2) := by
    simp only [u, v]; unfold Ibar; field_simp [h1p.ne', h4d2.ne']; ring
  have hdiff : q1Lin a d x y ^ 2 + q1Lin a d y x ^ 2 + 2 * d * q1Lin a d x y * q1Lin a d y x -
      ((a - 2 * (x + d * y)) / 4) ^ 2 =
      (((4 - d ^ 2) * u - d * (2 + d ^ 2) * v) ^ 2 + 12 * d ^ 2 * (1 - d ^ 2) * v ^ 2) /
        (4 - d ^ 2) ^ 3 := by
    rw [hq3_uv]
    have h1' : q1Lin a d x y = 2 * v / (4 - d ^ 2) := rfl
    have h2' : q1Lin a d y x = -2 * u / (4 - d ^ 2) := by unfold q1Lin; simp only [u]; ring
    rw [h1', h2']; field_simp [h4d2.ne']; ring
  have hnn : 0 ≤ (((4 - d ^ 2) * u - d * (2 + d ^ 2) * v) ^ 2 + 12 * d ^ 2 * (1 - d ^ 2) * v ^ 2) /
      (4 - d ^ 2) ^ 3 := by positivity
  linarith

lemma R2Star_le_R1Quad (a : ℝ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (I : Product → ℝ) :
    R2Star a d I ≤ R1Quad a d (I .A) (I .B) := by
  rw [R2Star_eq_R4_add_quad a hd0 hd1 I]; unfold R1Quad
  have hA := eval_wEC4_q2Star a hd0 hd1 I .A
  have hB := eval_wEC4_q2Star a hd0 hd1 I .B
  simp only [Product.other] at hA hB
  have hreg4 : 0 ≤ q1Lin a d (I .A) (I .B) ^ 2 + q1Lin a d (I .B) (I .A) ^ 2 +
      2 * d * q1Lin a d (I .A) (I .B) * q1Lin a d (I .B) (I .A) := by
    have : 0 < 1 - d ^ 2 := by nlinarith
    have hid : q1Lin a d (I .A) (I .B) ^ 2 + q1Lin a d (I .B) (I .A) ^ 2 +
        2 * d * q1Lin a d (I .A) (I .B) * q1Lin a d (I .B) (I .A) =
        (q1Lin a d (I .A) (I .B) + d * q1Lin a d (I .B) (I .A)) ^ 2 +
          (1 - d ^ 2) * q1Lin a d (I .B) (I .A) ^ 2 := by ring
    rw [hid]; positivity
  rcases classify_inv a d I with h | h | h | h | h | h
  · rw [(hA.1 h).2, (hB.1 ⟨h.2, h.1⟩).2]
  · rcases hA.2.1 h with ⟨_, _, hqA, _, hqB⟩
    rw [hqA, hqB]; linarith [reg2_quad_le hd0 hd1 h.1 h.2.1 h.2.2]
  · rcases hA.2.2.1 h with ⟨_, _, hqA, _, hqB⟩
    rw [hqA, hqB]; linarith [reg3_quad_le (a := a) (x := I .A) (y := I .B) hd0 hd1]
  · rcases hB.2.1 h with ⟨_, _, hqB, _, hqA⟩
    rw [hqA, hqB]; linarith [reg2_quad_le hd0 hd1 h.1 h.2.1 h.2.2]
  · rcases hB.2.2.1 h with ⟨_, _, hqB, _, hqA⟩
    rw [hqA, hqB]; linarith [reg3_quad_le (a := a) (x := I .B) (y := I .A) hd0 hd1]
  · rcases h with h4 | h4A | h4B
    · rw [(hA.2.2.2.1 h4).2, (hB.2.2.2.1 ⟨h4.2, h4.1⟩).2]; linarith
    · rcases hA.2.2.2.2 h4A with ⟨_, hqA, _, hqB⟩; rw [hqA, hqB]; linarith
    · rcases hB.2.2.2.2 h4B with ⟨_, hqB, _, hqA⟩; rw [hqA, hqB]; linarith

lemma R2Star_eq_R1Quad_on_reg1 (a : ℝ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    {I : Product → ℝ} (hA : I .A ≤ Ibar a d (I .B)) (hB : I .B ≤ Ibar a d (I .A)) :
    R2Star a d I = R1Quad a d (I .A) (I .B) := by
  rw [R2Star_eq_R4_add_quad a hd0 hd1 I]; unfold R1Quad
  have hspecA := eval_wEC4_q2Star a hd0 hd1 I .A
  have hspecB := eval_wEC4_q2Star a hd0 hd1 I .B
  simp only [Product.other] at hspecA hspecB
  have h1p : 0 < 1 + d := by linarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have hbdry : ∀ (i : Product), I i < Ibar a d (I i.other) → I i.other = Ibar a d (I i) →
      q2Star a d I i = q1Lin a d (I i) (I i.other) ∧ q2Star a d I i.other = 0 := by
    intro i hlt heq
    have hsp := eval_wEC4_q2Star a hd0 hd1 I i
    rcases eq_or_lt_of_le hd0 with rfl | hdpos
    · have h3 : I i < Ibar a 0 (I i.other) ∧ Ihat a 0 (I i) ≤ I i.other ∧ 2 * 0 * I i.other < a - 2 * I i := by
        unfold Ibar at hlt heq ⊢; unfold Ihat; exact ⟨by linarith, by linarith, by linarith⟩
      rcases hsp.2.2.1 h3 with ⟨_, _, hqi, _, hqj⟩
      exact ⟨by rw [hqi]; unfold q1Lin Ibar; ring, hqj⟩
    · have hhat := (Ibar_le_Ihat_of_lt hd0 hd1 (Ibar_lt_half hd0 hd1 hlt heq.ge)).2 hdpos
      rcases hsp.2.1 ⟨hlt, heq.ge, by linarith⟩ with ⟨_, _, hqi, _, hqj⟩
      refine ⟨?_, hqj⟩
      rw [hqi, heq]; unfold q1Lin Ibar; field_simp [hdpos.ne', h1p.ne', h4d2.ne']; ring
  rcases eq_or_lt_of_le hA with hAeq | hAlt
  · rcases eq_or_lt_of_le hB with hBeq | hBlt
    · rw [(hspecA.2.2.2.1 ⟨hAeq.ge, hBeq.ge⟩).2, (hspecB.2.2.2.1 ⟨hBeq.ge, hAeq.ge⟩).2]
      have h1 : q1Lin a d (I .A) (I .B) = 0 := by unfold q1Lin; rw [hAeq]; ring
      have h2 : q1Lin a d (I .B) (I .A) = 0 := by unfold q1Lin; rw [hBeq]; ring
      rw [h1, h2]
    · rcases hbdry .B hBlt hAeq with ⟨hqB, hqA⟩
      simp only [Product.other] at hqA hqB
      have h1 : q1Lin a d (I .A) (I .B) = 0 := by unfold q1Lin; rw [hAeq]; ring
      rw [hqA, hqB, h1]
  · rcases eq_or_lt_of_le hB with hBeq | hBlt
    · rcases hbdry .A hAlt hBeq with ⟨hqA, hqB⟩
      simp only [Product.other] at hqA hqB
      have h2 : q1Lin a d (I .B) (I .A) = 0 := by unfold q1Lin; rw [hBeq]; ring
      rw [hqA, hqB, h2]
    · rw [(hspecA.1 ⟨hAlt, hBlt⟩).2, (hspecB.1 ⟨hBlt, hAlt⟩).2]

/-! ### 3. Quadratic structure of `G1Quad`, explicit 4-branch `invStar`, and period-1 separation -/

noncomputable def Lcoef (a d : ℝ) : ℝ := a * (3 - d) * (1 - d) / (2 - d) ^ 2
noncomputable def Ccoef (d : ℝ) : ℝ := (1 - d ^ 2) * (12 - d ^ 2) / (4 - d ^ 2) ^ 2
noncomputable def Mcoef (d : ℝ) : ℝ := 2 * d * (1 - d ^ 2) * (8 - d ^ 2) / (4 - d ^ 2) ^ 2
noncomputable def GActual (a d h : ℝ) (w1 I : Product → ℝ) : ℝ :=
  R2Star a d I - (w1 .A + h) * I .A - (w1 .B + h) * I .B
noncomputable def G1Quad (a d h wA wB IA IB : ℝ) : ℝ :=
  R1Quad a d IA IB - (wA + h) * IA - (wB + h) * IB
noncomputable def invSingle (a d h w : ℝ) : ℝ :=
  (2 + d) ^ 2 * (a * (3 - d) * (1 - d) - (2 - d) ^ 2 * (h + w)) / (2 * (12 - d ^ 2) * (1 - d ^ 2))
noncomputable def wcrit (a d h : ℝ) : ℝ := Lcoef a d - h
noncomputable def br1 (a d w : ℝ) : ℝ := (a * (1 - d) + d * w) / 2

lemma R1Quad_sub_zero (a d IA IB : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    R1Quad a d IA IB - R1Quad a d 0 0 =
      Lcoef a d * (IA + IB) - Ccoef d * (IA ^ 2 + IB ^ 2) - Mcoef d * IA * IB := by
  have h1p : 1 + d ≠ 0 := by linarith
  have h2m : 2 - d ≠ 0 := by linarith
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  unfold R1Quad R4 q1Lin Ibar Lcoef Ccoef Mcoef; field_simp; ring

lemma G1Quad_taylor (a d h wA wB x y x0 y0 : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    G1Quad a d h wA wB x y - G1Quad a d h wA wB x0 y0 =
      (Lcoef a d - (wA + h) - 2 * Ccoef d * x0 - Mcoef d * y0) * (x - x0) +
      (Lcoef a d - (wB + h) - 2 * Ccoef d * y0 - Mcoef d * x0) * (y - y0) -
      (Ccoef d * ((x - x0) ^ 2 + (y - y0) ^ 2) + Mcoef d * (x - x0) * (y - y0)) := by
  unfold G1Quad
  linear_combination R1Quad_sub_zero a d x y hd0 hd1 - R1Quad_sub_zero a d x0 y0 hd0 hd1

lemma quad_form_pos {d u v : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hne : u ≠ 0 ∨ v ≠ 0) :
    0 < Ccoef d * (u ^ 2 + v ^ 2) + Mcoef d * u * v := by
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h2p : 0 < 2 + d := by linarith
  have h3p : 0 < 3 + d := by linarith
  have h8d : 0 < 8 - d ^ 2 := by nlinarith
  have h2cm : 2 * Ccoef d - Mcoef d = 2 * (1 - d ^ 2) * (3 + d) / (2 + d) ^ 2 := by
    unfold Ccoef Mcoef; field_simp [h4d2.ne', h2p.ne']; ring
  have hMnn : 0 ≤ Mcoef d := by unfold Mcoef; positivity
  have h2cm_pos : 0 < 2 * Ccoef d - Mcoef d := by rw [h2cm]; positivity
  have hsum : 0 < u ^ 2 + v ^ 2 := by
    rcases hne with hu | hv
    · linarith [sq_pos_of_ne_zero hu, sq_nonneg v]
    · linarith [sq_nonneg u, sq_pos_of_ne_zero hv]
  have hid : Ccoef d * (u ^ 2 + v ^ 2) + Mcoef d * u * v =
      (2 * Ccoef d - Mcoef d) / 2 * (u ^ 2 + v ^ 2) + Mcoef d / 2 * (u + v) ^ 2 := by ring
  rw [hid]
  linarith [show 0 < (2 * Ccoef d - Mcoef d) / 2 * (u ^ 2 + v ^ 2) by positivity,
    show 0 ≤ Mcoef d / 2 * (u + v) ^ 2 by positivity]

lemma grad_at_invFOC (a d h wA wB : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    Lcoef a d - (wA + h) - 2 * Ccoef d * invFOC a d h wA wB - Mcoef d * invFOC a d h wB wA = 0 := by
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  have h2m : 2 - d ≠ 0 := by linarith
  have h3m : 3 - d ≠ 0 := by linarith
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  have h9d2 : 9 - d ^ 2 ≠ 0 := by nlinarith
  unfold Lcoef Ccoef Mcoef invFOC; field_simp; ring

lemma grad_at_invSingle (a d h w : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    Lcoef a d - (w + h) - 2 * Ccoef d * invSingle a d h w = 0 := by
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  have h2m : 2 - d ≠ 0 := by linarith
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  have h12d2 : 12 - d ^ 2 ≠ 0 := by nlinarith
  unfold Lcoef Ccoef invSingle; field_simp; ring

lemma grad_B_at_invSingle (a d h wA wB : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    Lcoef a d - (wB + h) - Mcoef d * invSingle a d h wA =
      2 * (9 - d ^ 2) * (1 - d ^ 2) / (12 - d ^ 2) * invFOC a d h wB wA := by
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  have h2m : 2 - d ≠ 0 := by linarith
  have h3m : 3 - d ≠ 0 := by linarith
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  have h9d2 : 9 - d ^ 2 ≠ 0 := by nlinarith
  have h12d2 : 12 - d ^ 2 ≠ 0 := by nlinarith
  unfold Lcoef Mcoef invSingle invFOC; field_simp; ring

lemma invFOC_add_mul_eq_invSingle (a d h wA wB : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    invFOC a d h wA wB + (d * (8 - d ^ 2) / (12 - d ^ 2)) * invFOC a d h wB wA =
      invSingle a d h wA := by
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  have h3m : 3 - d ≠ 0 := by linarith
  have h9d2 : 9 - d ^ 2 ≠ 0 := by nlinarith
  have h12d2 : 12 - d ^ 2 ≠ 0 := by nlinarith
  unfold invFOC invSingle; field_simp; ring

lemma invSingle_eq_mul_wcrit (a d h w : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    invSingle a d h w = (4 - d ^ 2) ^ 2 / (2 * (12 - d ^ 2) * (1 - d ^ 2)) * (wcrit a d h - w) := by
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  have h2m : 2 - d ≠ 0 := by linarith
  have h12d2 : 12 - d ^ 2 ≠ 0 := by nlinarith
  unfold invSingle wcrit Lcoef; field_simp; ring

lemma wcrit_eq_wLL_sub (a d h : ℝ) (_hd0 : 0 ≤ d) (hd1 : d < 1) :
    wcrit a d h = wLL a d - (h - hSSNI a d) := by
  have h2m : 2 - d ≠ 0 := by linarith
  unfold wcrit Lcoef wLL hSSNI; field_simp; ring

lemma invSingle_lt_Ibar0 {a d h w : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh : hSSNI a d ≤ h) (hw : 0 ≤ w) :
    invSingle a d h w < Ibar a d 0 := by
  have h1m : 0 < 1 - d := by linarith
  have h1p : 0 < 1 + d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h2m : 0 < 2 - d := by linarith
  have h2p : 0 < 2 + d := by linarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  have hid : Ibar a d 0 - invSingle a d h w =
      a * (2 + d) * (4 + d ^ 2) / (4 * (1 + d) * (12 - d ^ 2)) +
      (4 - d ^ 2) ^ 2 * (h - hSSNI a d + w) / (2 * (12 - d ^ 2) * (1 - d ^ 2)) := by
    unfold Ibar invSingle hSSNI; field_simp [h1p.ne', h1d2.ne', h2m.ne', h12d2.ne']; ring
  have ht1 : 0 < a * (2 + d) * (4 + d ^ 2) / (4 * (1 + d) * (12 - d ^ 2)) := by positivity
  have ht2 : 0 ≤ (4 - d ^ 2) ^ 2 * (h - hSSNI a d + w) / (2 * (12 - d ^ 2) * (1 - d ^ 2)) := by
    have : 0 ≤ h - hSSNI a d + w := by linarith
    positivity
  linarith

lemma unique_GActual_max_of_KKT {a d h : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    {w1 : Product → ℝ} {x0 y0 : ℝ}
    (hregA : x0 ≤ Ibar a d y0) (hregB : y0 ≤ Ibar a d x0)
    (hgA_le : Lcoef a d - (w1 .A + h) - 2 * Ccoef d * x0 - Mcoef d * y0 ≤ 0)
    (hgB_le : Lcoef a d - (w1 .B + h) - 2 * Ccoef d * y0 - Mcoef d * x0 ≤ 0)
    (hcsA : (Lcoef a d - (w1 .A + h) - 2 * Ccoef d * x0 - Mcoef d * y0) * x0 = 0)
    (hcsB : (Lcoef a d - (w1 .B + h) - 2 * Ccoef d * y0 - Mcoef d * x0) * y0 = 0) :
    ∀ I : Product → ℝ, Nonneg I →
      GActual a d h w1 I ≤ GActual a d h w1 (pair x0 y0) ∧
      (GActual a d h w1 I = GActual a d h w1 (pair x0 y0) → I = pair x0 y0) := by
  intro I hI
  have h0eq : GActual a d h w1 (pair x0 y0) = G1Quad a d h (w1 .A) (w1 .B) x0 y0 := by
    unfold GActual G1Quad; rw [R2Star_eq_R1Quad_on_reg1 a hd0 hd1 hregA hregB]; rfl
  have hIle : GActual a d h w1 I ≤ G1Quad a d h (w1 .A) (w1 .B) (I .A) (I .B) := by
    unfold GActual G1Quad; linarith [R2Star_le_R1Quad a hd0 hd1 I]
  have htay := G1Quad_taylor a d h (w1 .A) (w1 .B) (I .A) (I .B) x0 y0 hd0 hd1
  have hlinA : (Lcoef a d - (w1 .A + h) - 2 * Ccoef d * x0 - Mcoef d * y0) * (I .A - x0) ≤ 0 := by
    linarith [mul_nonpos_of_nonpos_of_nonneg hgA_le (hI .A)]
  have hlinB : (Lcoef a d - (w1 .B + h) - 2 * Ccoef d * y0 - Mcoef d * x0) * (I .B - y0) ≤ 0 := by
    linarith [mul_nonpos_of_nonpos_of_nonneg hgB_le (hI .B)]
  by_cases heq : I .A = x0 ∧ I .B = y0
  · have hIeq : I = pair x0 y0 := funext fun i => by cases i <;> [exact heq.1; exact heq.2]
    rw [hIeq]; exact ⟨le_rfl, fun _ => rfl⟩
  · have hne : I .A - x0 ≠ 0 ∨ I .B - y0 ≠ 0 := by
      by_contra h'; push Not at h'; exact heq ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hlt : GActual a d h w1 I < GActual a d h w1 (pair x0 y0) := by
      linarith [quad_form_pos hd0 hd1 hne]
    exact ⟨hlt.le, fun h => by linarith⟩

noncomputable def invStarPair (a d h wA wB : ℝ) : ℝ × ℝ :=
  if 0 ≤ invFOC a d h wA wB ∧ 0 ≤ invFOC a d h wB wA then
    (invFOC a d h wA wB, invFOC a d h wB wA)
  else if invFOC a d h wA wB < 0 ∧ 0 ≤ invSingle a d h wB then
    (0, invSingle a d h wB)
  else if invFOC a d h wB wA < 0 ∧ 0 ≤ invSingle a d h wA then
    (invSingle a d h wA, 0)
  else
    (0, 0)

noncomputable def invStar (a d h wA wB : ℝ) : Product → ℝ :=
  pair (invStarPair a d h wA wB).1 (invStarPair a d h wA wB).2

lemma invStar_spec {a d h wA wB : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh : hSSNI a d ≤ h) (hwA : 0 ≤ wA) (hwB : 0 ≤ wB) :
    let I := invStar a d h wA wB
    Nonneg I ∧
    (I .A < Ibar a d (I .B) ∧ I .B < Ibar a d (I .A)) ∧
    (∀ J : Product → ℝ, Nonneg J →
      GActual a d h (pair wA wB) J ≤ GActual a d h (pair wA wB) I ∧
      (GActual a d h (pair wA wB) J = GActual a d h (pair wA wB) I → J = I)) ∧
    pi2Star a d I .A = profit2FOC a d (I .A) (I .B) ∧
    pi2Star a d I .B = profit2FOC a d (I .B) (I .A) := by
  have h1p : 0 < 1 + d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h2p : 0 < 2 + d := by linarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h8d2 : 0 < 8 - d ^ 2 := by nlinarith
  have h9d2 : 0 < 9 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  have hC : 0 < Ccoef d := by unfold Ccoef; positivity
  have hIbar0_pos : 0 < Ibar a d 0 := by unfold Ibar; simp only [mul_zero, sub_zero]; positivity
  have hltA := invSingle_lt_Ibar0 ha hd0 hd1 hh hwA
  have hltB := invSingle_lt_Ibar0 ha hd0 hd1 hh hwB
  have hpi2_of_reg1 : ∀ I : Product → ℝ, I .A < Ibar a d (I .B) → I .B < Ibar a d (I .A) →
      pi2Star a d I .A = profit2FOC a d (I .A) (I .B) ∧ pi2Star a d I .B = profit2FOC a d (I .B) (I .A) := by
    intro I hA hB
    have hspA := (eval_wEC4_q2Star a hd0 hd1 I .A).1 ⟨hA, hB⟩
    have hspB := (eval_wEC4_q2Star a hd0 hd1 I .B).1 ⟨hB, hA⟩
    simp only [Product.other] at hspA hspB
    constructor
    · unfold pi2Star profit2FOC w2FOC q2FOC; rw [hspA.1, hspA.2]; unfold q1Lin Ibar
      field_simp [h1p.ne', h1d2.ne', h4d2.ne']; ring
    · unfold pi2Star profit2FOC w2FOC q2FOC; rw [hspB.1, hspB.2]; unfold q1Lin Ibar
      field_simp [h1p.ne', h1d2.ne', h4d2.ne']; ring
  intro I
  have hKKT_goal : Nonneg I ∧ (I .A < Ibar a d (I .B) ∧ I .B < Ibar a d (I .A)) ∧
      (Lcoef a d - (wA + h) - 2 * Ccoef d * I .A - Mcoef d * I .B ≤ 0) ∧
      (Lcoef a d - (wB + h) - 2 * Ccoef d * I .B - Mcoef d * I .A ≤ 0) ∧
      ((Lcoef a d - (wA + h) - 2 * Ccoef d * I .A - Mcoef d * I .B) * I .A = 0) ∧
      ((Lcoef a d - (wB + h) - 2 * Ccoef d * I .B - Mcoef d * I .A) * I .B = 0) := by
    simp only [I, invStar, invStarPair, pair]
    split_ifs with hc1 hc2 hc3
    · refine ⟨fun i => by cases i <;> [exact hc1.1; exact hc1.2], ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · have hrel := invFOC_add_mul_eq_invSingle a d h wA wB hd0 hd1
        have hcoef : d / 2 ≤ d * (8 - d ^ 2) / (12 - d ^ 2) := by
          have : d * (8 - d ^ 2) / (12 - d ^ 2) - d / 2 = d * (4 - d ^ 2) / (2 * (12 - d ^ 2)) := by
            field_simp [h12d2.ne']; ring
          linarith [show 0 ≤ d * (4 - d ^ 2) / (2 * (12 - d ^ 2)) by positivity]
        have hmul : (d / 2) * invFOC a d h wB wA ≤ (d * (8 - d ^ 2) / (12 - d ^ 2)) * invFOC a d h wB wA :=
          mul_le_mul_of_nonneg_right hcoef hc1.2
        have : Ibar a d (invFOC a d h wB wA) = Ibar a d 0 - (d / 2) * invFOC a d h wB wA := by unfold Ibar; ring
        linarith
      · have hrel := invFOC_add_mul_eq_invSingle a d h wB wA hd0 hd1
        have hcoef : d / 2 ≤ d * (8 - d ^ 2) / (12 - d ^ 2) := by
          have : d * (8 - d ^ 2) / (12 - d ^ 2) - d / 2 = d * (4 - d ^ 2) / (2 * (12 - d ^ 2)) := by
            field_simp [h12d2.ne']; ring
          linarith [show 0 ≤ d * (4 - d ^ 2) / (2 * (12 - d ^ 2)) by positivity]
        have hmul : (d / 2) * invFOC a d h wA wB ≤ (d * (8 - d ^ 2) / (12 - d ^ 2)) * invFOC a d h wA wB :=
          mul_le_mul_of_nonneg_right hcoef hc1.1
        have : Ibar a d (invFOC a d h wA wB) = Ibar a d 0 - (d / 2) * invFOC a d h wA wB := by unfold Ibar; ring
        linarith
      · rw [grad_at_invFOC a d h wA wB hd0 hd1]
      · rw [grad_at_invFOC a d h wB wA hd0 hd1]
      · rw [grad_at_invFOC a d h wA wB hd0 hd1, zero_mul]
      · rw [grad_at_invFOC a d h wB wA hd0 hd1, zero_mul]
    · refine ⟨fun i => by cases i <;> [exact le_rfl; exact hc2.2], ⟨?_, hltB⟩, ?_, ?_, by ring, ?_⟩
      · have : Ibar a d (invSingle a d h wB) = Ibar a d 0 - (d / 2) * invSingle a d h wB := by unfold Ibar; ring
        nlinarith
      · simp only [mul_zero, sub_zero]; rw [grad_B_at_invSingle a d h wB wA hd0 hd1]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hc2.1.le
      · simp only [mul_zero, sub_zero]; rw [grad_at_invSingle a d h wB hd0 hd1]
      · simp only [mul_zero, sub_zero]; rw [grad_at_invSingle a d h wB hd0 hd1, zero_mul]
    · refine ⟨fun i => by cases i <;> [exact hc3.2; exact le_rfl], ⟨hltA, ?_⟩, ?_, ?_, ?_, by ring⟩
      · have : Ibar a d (invSingle a d h wA) = Ibar a d 0 - (d / 2) * invSingle a d h wA := by unfold Ibar; ring
        nlinarith
      · simp only [mul_zero, sub_zero]; rw [grad_at_invSingle a d h wA hd0 hd1]
      · simp only [mul_zero, sub_zero]; rw [grad_B_at_invSingle a d h wA wB hd0 hd1]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hc3.1.le
      · simp only [mul_zero, sub_zero]; rw [grad_at_invSingle a d h wA hd0 hd1, zero_mul]
    · set ρ := d * (8 - d ^ 2) / (12 - d ^ 2)
      have hρ0 : 0 ≤ ρ := by simp only [ρ]; positivity
      have hρ1 : ρ < 1 := by
        simp only [ρ]; rw [div_lt_one h12d2]
        have : 12 - d ^ 2 - d * (8 - d ^ 2) = (2 - d) ^ 2 * (3 + d) := by ring
        have : 0 < (2 - d) ^ 2 * (3 + d) := by
          have : 0 < 2 - d := by linarith
          have : 0 < 3 + d := by linarith
          positivity
        linarith
      have hrelA := invFOC_add_mul_eq_invSingle a d h wA wB hd0 hd1
      have hrelB := invFOC_add_mul_eq_invSingle a d h wB wA hd0 hd1
      have hsA_le : invSingle a d h wA ≤ 0 := by
        by_contra hpos; push Not at hpos
        have hFB : 0 ≤ invFOC a d h wB wA := by by_contra h'; push Not at h'; exact hc3 ⟨h', hpos.le⟩
        have hFA : invFOC a d h wA wB < 0 := by by_contra h'; push Not at h'; exact hc1 ⟨h', hFB⟩
        have hsB_neg : invSingle a d h wB < 0 := by by_contra h'; push Not at h'; exact hc2 ⟨hFA, h'⟩
        have hcomb : invSingle a d h wA - ρ * invSingle a d h wB = (1 - ρ ^ 2) * invFOC a d h wA wB := by
          simp only [ρ]; linear_combination -hrelA + (d * (8 - d ^ 2) / (12 - d ^ 2)) * hrelB
        have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
        nlinarith
      have hsB_le : invSingle a d h wB ≤ 0 := by
        by_contra hpos; push Not at hpos
        have hFA : 0 ≤ invFOC a d h wA wB := by by_contra h'; push Not at h'; exact hc2 ⟨h', hpos.le⟩
        have hFB : invFOC a d h wB wA < 0 := by by_contra h'; push Not at h'; exact hc1 ⟨hFA, h'⟩
        have hsA_neg : invSingle a d h wA < 0 := by by_contra h'; push Not at h'; exact hc3 ⟨hFB, h'⟩
        have hcomb : invSingle a d h wB - ρ * invSingle a d h wA = (1 - ρ ^ 2) * invFOC a d h wB wA := by
          simp only [ρ]; linear_combination -hrelB + (d * (8 - d ^ 2) / (12 - d ^ 2)) * hrelA
        have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
        nlinarith
      refine ⟨fun i => by cases i <;> exact le_rfl, ⟨hIbar0_pos, hIbar0_pos⟩, ?_, ?_, by ring, by ring⟩
      · have := grad_at_invSingle a d h wA hd0 hd1; nlinarith
      · have := grad_at_invSingle a d h wB hd0 hd1; nlinarith
  rcases hKKT_goal with ⟨hnn, ⟨hregA, hregB⟩, hgA, hgB, hcsA, hcsB⟩
  have huniq := unique_GActual_max_of_KKT (h := h) (w1 := pair wA wB) hd0 hd1 hregA.le hregB.le hgA hgB hcsA hcsB
  have hIeq : pair (I .A) (I .B) = I := funext fun i => by cases i <;> rfl
  rw [hIeq] at huniq
  have hpi2 := hpi2_of_reg1 I hregA hregB
  exact ⟨hnn, ⟨hregA, hregB⟩, huniq, hpi2.1, hpi2.2⟩

lemma ssResellerTotal_decomp {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    {resp2 : (Product → ℝ) → (Product → ℝ) → (Product → ℝ)}
    {price2 : (Product → ℝ) → ℝ≥0 × ℝ≥0}
    (h2b : Stage2bOptimal a d resp2) (h2a : Stage2aNash resp2 price2)
    (w1 : Product → ℝ) {y : Stock} (hy : y.Feasible) :
    ssResellerTotal a d h resp2 price2 w1 y =
      resellerProfit2 a d (fun _ => 0) w1 y.s1 + GActual a d h w1 y.inv := by
  have h2 := stage2_outcome_eq ha hd0 hd1 h2b h2a (fun i => (hy i).2)
  unfold ssResellerTotal resellerProfit resellerTerm pricesAfter planAfter GActual Plan.q1 Plan.s2
  have hR := h2.2.2; unfold resellerProfit2 at hR ⊢; simp only [add_zero]; linear_combination hR

lemma period1_unique_for_large_h {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh : hSSNI a d ≤ h)
    {resp2 : (Product → ℝ) → (Product → ℝ) → (Product → ℝ)}
    {price2 : (Product → ℝ) → ℝ≥0 × ℝ≥0}
    (h2b : Stage2bOptimal a d resp2) (h2a : Stage2aNash resp2 price2)
    {wA wB : ℝ} (hwA : 0 ≤ wA) (hwB : 0 ≤ wB) {y : Stock}
    (hy : Period1BestResponse a d h resp2 price2 (pair wA wB) y) :
    y.s1 = q2EC2 a d (fun _ => 0) (pair wA wB) ∧ y.inv = invStar a d h wA wB := by
  have hw1 : Nonneg (pair wA wB) := fun i => by cases i <;> [exact hwA; exact hwB]
  have h1 := lemma_EC_1 a d ha hd0 hd1 (fun _ => 0) (pair wA wB) (fun _ => le_rfl) hw1
  have hs1_nn : Nonneg y.s1 := fun i => (hy.1 i).1
  have hI_nn : Nonneg y.inv := fun i => (hy.1 i).2
  let z1 : Stock := ⟨q2EC2 a d (fun _ => 0) (pair wA wB), y.inv⟩
  have hz1_feas : z1.Feasible := fun i => ⟨h1.1 i, hI_nn i⟩
  have hle1 := hy.2 z1 hz1_feas
  rw [ssResellerTotal_decomp ha hd0 hd1 h2b h2a (pair wA wB) hz1_feas,
    ssResellerTotal_decomp ha hd0 hd1 h2b h2a (pair wA wB) hy.1] at hle1
  have hs1_eq : y.s1 = q2EC2 a d (fun _ => 0) (pair wA wB) :=
    h1.2.2 _ hs1_nn (le_antisymm (h1.2.1 _ hs1_nn) (by linarith))
  have hstar := invStar_spec ha hd0 hd1 hh hwA hwB
  let z2 : Stock := ⟨y.s1, invStar a d h wA wB⟩
  have hz2_feas : z2.Feasible := fun i => ⟨hs1_nn i, hstar.1 i⟩
  have hle2 := hy.2 z2 hz2_feas
  rw [ssResellerTotal_decomp ha hd0 hd1 h2b h2a (pair wA wB) hz2_feas,
    ssResellerTotal_decomp ha hd0 hd1 h2b h2a (pair wA wB) hy.1] at hle2
  have hmax_eq : GActual a d h (pair wA wB) y.inv = GActual a d h (pair wA wB) (invStar a d h wA wB) :=
    le_antisymm (hstar.2.2.1 y.inv hI_nn).1 (by linarith)
  exact ⟨hs1_eq, (hstar.2.2.1 y.inv hI_nn).2 hmax_eq⟩

lemma payoff_eq_explicit {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh : hSSNI a d ≤ h) {σ : SSProfile} (hσ : σ.IsSPE a d h) (wA wB : ℝ≥0) :
    let I := invStar a d h (wA : ℝ) (wB : ℝ)
    σ.payoff .A wA wB =
      (wA : ℝ) * (q2EC2 a d (fun _ => 0) (pair (wA : ℝ) (wB : ℝ)) .A + I .A) +
        profit2FOC a d (I .A) (I .B) ∧
    σ.payoff .B wA wB =
      (wB : ℝ) * (q2EC2 a d (fun _ => 0) (pair (wA : ℝ) (wB : ℝ)) .B + I .B) +
        profit2FOC a d (I .B) (I .A) := by
  have hw1 : Nonneg (pair (wA : ℝ) (wB : ℝ)) := fun i => by cases i <;> exact NNReal.coe_nonneg _
  have h1b := hσ.2.2.1 (pair (wA : ℝ) (wB : ℝ)) hw1
  have hp1 := period1_unique_for_large_h ha hd0 hd1 hh hσ.1 hσ.2.1 (NNReal.coe_nonneg wA) (NNReal.coe_nonneg wB) h1b
  have hstar := invStar_spec ha hd0 hd1 hh (NNReal.coe_nonneg wA) (NNReal.coe_nonneg wB)
  have h2 := stage2_outcome_eq ha hd0 hd1 hσ.1 hσ.2.1 (fun i => (h1b.1 i).2)
  constructor
  · unfold SSProfile.payoff supplierProfit pricesAfter planAfter Plan.q1; simp only
    rw [h2.2.1 .A, hp1.1, hp1.2, hstar.2.2.2.1]; rfl
  · unfold SSProfile.payoff supplierProfit pricesAfter planAfter Plan.q1; simp only
    rw [h2.2.1 .B, hp1.1, hp1.2, hstar.2.2.2.2]; rfl

/-! ### 4. Single-inventory profit `PA` Taylor expansion and `invStar` simplifications -/

noncomputable def PA (a d h wA wB : ℝ) : ℝ :=
  wA * (s1EC6 a d wA wB + invSingle a d h wA) + profit2FOC a d (invSingle a d h wA) 0

noncomputable def dPA (a d h w0 wB : ℝ) : ℝ :=
  (a * (1 - d) - 2 * w0 + d * wB) / (2 * (1 - d ^ 2)) +
  invSingle a d h w0 - (4 - d ^ 2) ^ 2 / (2 * (12 - d ^ 2) * (1 - d ^ 2)) * w0 +
  8 / (12 - d ^ 2) * (Ibar a d 0 - invSingle a d h w0)

noncomputable def Ksingle (d : ℝ) : ℝ :=
  ((12 - d ^ 2) ^ 2 + (8 - d ^ 2) * (4 - d ^ 2) ^ 2) / (2 * (12 - d ^ 2) ^ 2 * (1 - d ^ 2))

lemma PA_taylor (a d h w0 wB t : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    PA a d h (w0 + t) wB - PA a d h w0 wB = dPA a d h w0 wB * t - Ksingle d * t ^ 2 := by
  have h1p : 1 + d ≠ 0 := by linarith
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  have h12d2 : 12 - d ^ 2 ≠ 0 := by nlinarith
  unfold PA dPA Ksingle s1EC6 invSingle profit2FOC w2FOC q2FOC Ibar
  field_simp; ring

lemma Ksingle_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < Ksingle d := by
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h8d2 : 0 < 8 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  unfold Ksingle; positivity

lemma dPA_at_wcrit_wLL {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (hh : hSSNI a d ≤ h) :
    0 ≤ dPA a d h (wcrit a d h) (wLL a d) := by
  have h1p : 0 < 1 + d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h2m : 0 < 2 - d := by linarith
  have h2p : 0 < 2 + d := by linarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  have hid : dPA a d h (wcrit a d h) (wLL a d) =
      a * d ^ 2 * (2 + d) / (2 * (12 - d ^ 2) * (1 + d)) +
      (2 * (12 - d ^ 2) + (4 - d ^ 2) ^ 2) / (2 * (12 - d ^ 2) * (1 - d ^ 2)) * (h - hSSNI a d) := by
    unfold dPA invSingle wcrit Lcoef wLL hSSNI Ibar
    field_simp [h1p.ne', h1d2.ne', h2m.ne', h12d2.ne']; ring
  rw [hid]
  have hgap : 0 ≤ h - hSSNI a d := by linarith
  positivity

lemma dPA_at_br1_pos {a d h wA : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh : hSSNI a d < h) (hwA : wA < wcrit a d h) :
    0 < dPA a d h wA (br1 a d wA) := by
  have h1p : 0 < 1 + d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h2m : 0 < 2 - d := by linarith
  have h2p : 0 < 2 + d := by linarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h8d2 : 0 < 8 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  have hid : dPA a d h wA (br1 a d wA) =
      a * d ^ 2 * (2 + d) / (2 * (12 - d ^ 2) * (1 + d)) +
      ((12 - d ^ 2) * (4 - d ^ 2) + 2 * (4 - d ^ 2) ^ 2) / (4 * (12 - d ^ 2) * (1 - d ^ 2)) *
        (h - hSSNI a d) +
      ((4 - d ^ 2) * (12 - d ^ 2) ^ 2 + 4 * (8 - d ^ 2) * (4 - d ^ 2) ^ 2) /
        (4 * (12 - d ^ 2) ^ 2 * (1 - d ^ 2)) * (wcrit a d h - wA) := by
    unfold dPA br1 invSingle wcrit Lcoef hSSNI Ibar
    field_simp [h1p.ne', h1d2.ne', h2m.ne', h12d2.ne']; ring
  rw [hid]
  have hgap1 : 0 < h - hSSNI a d := by linarith
  have hgap2 : 0 < wcrit a d h - wA := by linarith
  have ht1 : 0 ≤ a * d ^ 2 * (2 + d) / (2 * (12 - d ^ 2) * (1 + d)) := by positivity
  have ht2 : 0 < ((12 - d ^ 2) * (4 - d ^ 2) + 2 * (4 - d ^ 2) ^ 2) /
      (4 * (12 - d ^ 2) * (1 - d ^ 2)) * (h - hSSNI a d) := by positivity
  have ht3 : 0 < ((4 - d ^ 2) * (12 - d ^ 2) ^ 2 + 4 * (8 - d ^ 2) * (4 - d ^ 2) ^ 2) /
      (4 * (12 - d ^ 2) ^ 2 * (1 - d ^ 2)) * (wcrit a d h - wA) := by positivity
  linarith

lemma invStar_of_invSingleB_nonpos {a d h wA wB : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh : hSSNI a d ≤ h) (hwA : 0 ≤ wA) (hwB : 0 ≤ wB) (hB : invSingle a d h wB ≤ 0) :
    invStar a d h wA wB = if invSingle a d h wA ≤ 0 then pair 0 0 else pair (invSingle a d h wA) 0 := by
  have h1p : 0 < 1 + d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h2p : 0 < 2 + d := by linarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h8d2 : 0 < 8 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  have hC : 0 < Ccoef d := by unfold Ccoef; positivity
  have hM : 0 ≤ Mcoef d := by unfold Mcoef; positivity
  have hIbar0_pos : 0 < Ibar a d 0 := by unfold Ibar; simp only [mul_zero, sub_zero]; positivity
  have hstar := invStar_spec ha hd0 hd1 hh hwA hwB
  split_ifs with hA
  · have huniq := unique_GActual_max_of_KKT (h := h) (w1 := pair wA wB) hd0 hd1 hIbar0_pos.le hIbar0_pos.le
      (by simp only [pair, mul_zero, sub_zero]; linarith [grad_at_invSingle a d h wA hd0 hd1, mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 * Ccoef d) hA])
      (by simp only [pair, mul_zero, sub_zero]; linarith [grad_at_invSingle a d h wB hd0 hd1, mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 * Ccoef d) hB])
      (by ring) (by ring)
    exact (huniq _ hstar.1).2 (le_antisymm (huniq _ hstar.1).1
      (hstar.2.2.1 (pair 0 0) (fun i => by cases i <;> exact le_rfl)).1)
  · push Not at hA
    have hltA := invSingle_lt_Ibar0 ha hd0 hd1 hh hwA
    have h0lt : 0 < Ibar a d (invSingle a d h wA) := by
      have : Ibar a d (invSingle a d h wA) = Ibar a d 0 - (d / 2) * invSingle a d h wA := by unfold Ibar; ring
      nlinarith
    have huniq := unique_GActual_max_of_KKT (h := h) (w1 := pair wA wB) hd0 hd1 hltA.le h0lt.le
      (by simp only [pair, mul_zero, sub_zero]; rw [grad_at_invSingle a d h wA hd0 hd1])
      (by simp only [pair, mul_zero, sub_zero]
          have h1 := grad_at_invSingle a d h wB hd0 hd1
          have h2 : 2 * Ccoef d * invSingle a d h wB ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hB
          have h3 : 0 ≤ Mcoef d * invSingle a d h wA := mul_nonneg hM hA.le
          linarith)
      (by simp only [pair, mul_zero, sub_zero]; rw [grad_at_invSingle a d h wA hd0 hd1, zero_mul]) (by ring)
    exact (huniq _ hstar.1).2 (le_antisymm (huniq _ hstar.1).1
      (hstar.2.2.1 (pair (invSingle a d h wA) 0) (fun i => by cases i <;> [exact hA.le; exact le_rfl])).1)

lemma invStar_of_singleA {a d h wA wB : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh : hSSNI a d ≤ h) (hwA : 0 ≤ wA) (hwB : 0 ≤ wB)
    (hA : 0 ≤ invSingle a d h wA) (hB : invFOC a d h wB wA ≤ 0) :
    invStar a d h wA wB = pair (invSingle a d h wA) 0 := by
  have h1p : 0 < 1 + d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h2p : 0 < 2 + d := by linarith
  have h9d2 : 0 < 9 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  have hIbar0_pos : 0 < Ibar a d 0 := by unfold Ibar; simp only [mul_zero, sub_zero]; positivity
  have hltA := invSingle_lt_Ibar0 ha hd0 hd1 hh hwA
  have h0lt : 0 < Ibar a d (invSingle a d h wA) := by
    have : Ibar a d (invSingle a d h wA) = Ibar a d 0 - (d / 2) * invSingle a d h wA := by unfold Ibar; ring
    nlinarith
  have hstar := invStar_spec ha hd0 hd1 hh hwA hwB
  have huniq := unique_GActual_max_of_KKT (h := h) (w1 := pair wA wB) hd0 hd1 hltA.le h0lt.le
    (by simp only [pair, mul_zero, sub_zero]; rw [grad_at_invSingle a d h wA hd0 hd1])
    (by simp only [pair, mul_zero, sub_zero]; rw [grad_B_at_invSingle a d h wA wB hd0 hd1]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hB)
    (by simp only [pair, mul_zero, sub_zero]; rw [grad_at_invSingle a d h wA hd0 hd1, zero_mul]) (by ring)
  exact (huniq _ hstar.1).2 (le_antisymm (huniq _ hstar.1).1
    (hstar.2.2.1 (pair (invSingle a d h wA) 0) (fun i => by cases i <;> [exact hA; exact le_rfl])).1)

/-! ### 5. Matching Table 2 SSNI outcome and Part 1 (existence for `h ≥ hSSNI`) -/

lemma matchesSSNI_of_prices {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh : hSSNI a d ≤ h) {σ : SSProfile} (hσ : σ.IsSPE a d h)
    (hwA : (σ.w1A : ℝ) = wLL a d) (hwB : (σ.w1B : ℝ) = wLL a d) :
    MatchesSSNI a d (σ.outcome a d h) := by
  have h1m : 0 < 1 - d := by linarith
  have h1p : 0 < 1 + d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h2m : 0 < 2 - d := by linarith
  have h2p : 0 < 2 + d := by linarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  have hwLL_pos : 0 < wLL a d := by unfold wLL; positivity
  have hw1_eq : σ.w1 = pair (wLL a d) (wLL a d) := funext fun i => by cases i <;> [exact hwA; exact hwB]
  have hw1_nn : Nonneg σ.w1 := by rw [hw1_eq]; exact fun i => by cases i <;> exact hwLL_pos.le
  have h1b := hσ.2.2.1 σ.w1 hw1_nn
  rw [hw1_eq] at h1b
  have hp1 := period1_unique_for_large_h ha hd0 hd1 hh hσ.1 hσ.2.1 hwLL_pos.le hwLL_pos.le h1b
  have hsing_le : invSingle a d h (wLL a d) ≤ 0 := by
    rw [invSingle_eq_mul_wcrit a d h (wLL a d) hd0 hd1, wcrit_eq_wLL_sub a d h hd0 hd1]
    have : wLL a d - (h - hSSNI a d) - wLL a d = -(h - hSSNI a d) := by ring
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hinv_eq : (σ.resp1 σ.w1).inv = pair 0 0 := by
    rw [hw1_eq, hp1.2, invStar_of_invSingleB_nonpos ha hd0 hd1 hh hwLL_pos.le hwLL_pos.le hsing_le, if_pos hsing_le]
  have hs1_eq : (σ.resp1 σ.w1).s1 = pair (qSSNI a d) (qSSNI a d) := by
    rw [hw1_eq, hp1.1]
    have hwb : wLL a d ≤ a * (1 - d) + d * wLL a d := by
      have : a * (1 - d) + d * wLL a d - wLL a d = a * (1 - d) / (2 - d) := by
        unfold wLL; field_simp [h2m.ne']; ring
      linarith [show 0 < a * (1 - d) / (2 - d) by positivity]
    funext i; unfold q2EC2 wbar2 pair; cases i <;> simp only [Product.other, mul_zero, sub_zero] <;>
      (rw [if_pos ⟨hwb, hwb⟩]; unfold wLL qSSNI; field_simp [h1m.ne', h1p.ne', h1d2.ne', h2m.ne']; ring)
  have h2 := stage2_outcome_eq ha hd0 hd1 hσ.1 hσ.2.1 (I := (σ.resp1 σ.w1).inv)
    (by rw [hinv_eq]; exact fun i => by cases i <;> exact le_rfl)
  have hIbar0_pos : 0 < Ibar a d 0 := by unfold Ibar; simp only [mul_zero, sub_zero]; positivity
  have hq2_eq : ∀ i, σ.resp2 (σ.resp1 σ.w1).inv (price2Fun σ.price2 (σ.resp1 σ.w1).inv) i = qSSNI a d := fun i => by
    rw [h2.1, hinv_eq]
    have hsp := (eval_wEC4_q2Star a hd0 hd1 (pair 0 0) i).1
    cases i <;> simp only [pair, Product.other] at hsp ⊢ <;>
      (rw [(hsp ⟨hIbar0_pos, hIbar0_pos⟩).2]; unfold q1Lin Ibar qSSNI; field_simp [h1p.ne', h2m.ne', h4d2.ne']; ring)
  have hw2_eq : ∀ i, price2Fun σ.price2 (σ.resp1 σ.w1).inv i = wSSNI a d := fun i => by
    have hpay := h2.2.1 i
    rw [hq2_eq i, hinv_eq] at hpay
    have hqpos : 0 < qSSNI a d := by unfold qSSNI; positivity
    have hpi2 : pi2Star a d (pair 0 0) i = wSSNI a d * qSSNI a d := by
      unfold pi2Star
      have hsp := (eval_wEC4_q2Star a hd0 hd1 (pair 0 0) i).1
      cases i <;> simp only [pair, Product.other] at hsp ⊢ <;>
        (rcases hsp ⟨hIbar0_pos, hIbar0_pos⟩ with ⟨hw, hq⟩; rw [hw, hq]; unfold q1Lin Ibar wSSNI qSSNI
         field_simp [h1p.ne', h1d2.ne', h2m.ne', h4d2.ne']; ring)
    rw [hpi2] at hpay; rw [hinv_eq]; exact mul_right_cancel₀ hqpos.ne' hpay
  have hw1_i : ∀ i, σ.w1 i = wSSNI a d := fun i => by rw [hw1_eq]; cases i <;> rfl
  have hs1_i : ∀ i, (σ.resp1 σ.w1).s1 i = qSSNI a d := fun i => by rw [hs1_eq]; cases i <;> rfl
  have hinv_i : ∀ i, (σ.resp1 σ.w1).inv i = 0 := fun i => by rw [hinv_eq]; cases i <;> rfl
  have hsumq : qSSNI a d + qSSNI a d = sumqSSNI a d := by unfold qSSNI sumqSSNI; field_simp [h1p.ne', h2m.ne']; ring
  have hPi : wSSNI a d * qSSNI a d + wSSNI a d * qSSNI a d = PiSSNI a d := by
    unfold wSSNI qSSNI PiSSNI; field_simp [h1p.ne', h2m.ne']; ring
  have hpi : 2 * ((a - qSSNI a d - d * qSSNI a d) * qSSNI a d - wSSNI a d * qSSNI a d +
      (a - qSSNI a d - d * qSSNI a d) * qSSNI a d - wSSNI a d * qSSNI a d) = piSSNI a d := by
    unfold qSSNI wSSNI piSSNI; field_simp [h1p.ne', h2m.ne']; ring
  refine ⟨fun i => ?_, ?_⟩
  · unfold SSProfile.outcome outcomeOf pricesAfter planAfter supplierProfit; simp only [Plan.q1, Plan.s2]
    refine ⟨hw1_i i, hw2_eq i, ?_, hq2_eq i, hs1_i i, ?_, ?_, hinv_i i, ?_⟩
    · rw [hs1_i i, hinv_i i, add_zero]
    · rw [hq2_eq i, hinv_i i, add_zero]
    · rw [hs1_i i, hinv_i i, add_zero, hq2_eq i, hsumq]
    · rw [hw1_i i, hs1_i i, hinv_i i, add_zero, hw2_eq i, hq2_eq i, hPi]
  · unfold SSProfile.outcome outcomeOf pricesAfter planAfter resellerProfit resellerTerm marketPrice
    simp only [Plan.q1, Plan.s2, Product.other]
    rw [hw1_i .A, hw1_i .B, hw2_eq .A, hw2_eq .B, hs1_i .A, hs1_i .B, hinv_i .A, hinv_i .B,
      hq2_eq .A, hq2_eq .B]
    linarith [hpi]

lemma exists_SSNI_SPE {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (hh : hSSNI a d ≤ h) :
    ∃ σ : SSProfile, σ.IsSPE a d h ∧
      (σ.w1A : ℝ) = a * (1 - d) / (2 - d) ∧ (σ.w1B : ℝ) = a * (1 - d) / (2 - d) ∧
      MatchesSSNI a d (σ.outcome a d h) := by
  classical
  have h1m : 0 < 1 - d := by linarith
  have h1p : 0 < 1 + d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h2m : 0 < 2 - d := by linarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  have hwLL_pos : 0 < wLL a d := by unfold wLL; positivity
  let resp2 : (Product → ℝ) → (Product → ℝ) → (Product → ℝ) := q2EC2 a d
  let price2 : (Product → ℝ) → ℝ≥0 × ℝ≥0 := fun I => ((wEC4 a d I .A).toNNReal, (wEC4 a d I .B).toNNReal)
  have h2b : Stage2bOptimal a d resp2 := fun I hI w2 hw2 => by
    have h1 := lemma_EC_1 a d ha hd0 hd1 I w2 hI hw2; exact ⟨h1.1, h1.2.1⟩
  have h2a : Stage2aNash resp2 price2 := fun I hI => by
    have h2 := lemma_EC_2 a d ha hd0 hd1 resp2 h2b
    by_cases hex : ∃ i, I i < a / (2 * (1 + d))
    · exact (h2.2.2 I hI hex).2.2.1
    · push Not at hex
      have hzero := h2.2.1 I hI hex
      refine ⟨fun yA => ?_, fun yB => ?_⟩
      · unfold stage2Payoff
        rw [hzero (pair (yA : ℝ) ((price2 I).2 : ℝ)) (fun i => by cases i <;> exact NNReal.coe_nonneg _) .A,
          hzero (pair ((price2 I).1 : ℝ) ((price2 I).2 : ℝ)) (fun i => by cases i <;> exact NNReal.coe_nonneg _) .A,
          mul_zero, mul_zero]
      · unfold stage2Payoff
        rw [hzero (pair ((price2 I).1 : ℝ) (yB : ℝ)) (fun i => by cases i <;> exact NNReal.coe_nonneg _) .B,
          hzero (pair ((price2 I).1 : ℝ) ((price2 I).2 : ℝ)) (fun i => by cases i <;> exact NNReal.coe_nonneg _) .B,
          mul_zero, mul_zero]
  let resp1 : (Product → ℝ) → Stock := fun w1 =>
    if Nonneg w1 then ⟨q2EC2 a d (fun _ => 0) w1, invStar a d h (w1 .A) (w1 .B)⟩
    else ⟨fun _ => 0, fun _ => 0⟩
  have h1b : ∀ w1 : Product → ℝ, Nonneg w1 → Period1BestResponse a d h resp2 price2 w1 (resp1 w1) := by
    intro w1 hw1
    have h1 := lemma_EC_1 a d ha hd0 hd1 (fun _ => 0) w1 (fun _ => le_rfl) hw1
    have hstar := invStar_spec ha hd0 hd1 hh (hw1 .A) (hw1 .B)
    have hw1_pair : pair (w1 .A) (w1 .B) = w1 := funext fun i => by cases i <;> rfl
    have hy_feas : (resp1 w1).Feasible := by simp only [resp1, if_pos hw1]; exact fun i => ⟨h1.1 i, hstar.1 i⟩
    refine ⟨hy_feas, fun z hz => ?_⟩
    rw [ssResellerTotal_decomp ha hd0 hd1 h2b h2a w1 hz, ssResellerTotal_decomp ha hd0 hd1 h2b h2a w1 hy_feas]
    simp only [resp1, if_pos hw1]
    have hG := (hstar.2.2.1 z.inv (fun i => (hz i).2)).1
    rw [hw1_pair] at hG
    linarith [h1.2.1 z.s1 (fun i => (hz i).1)]
  let wstar : ℝ≥0 := (wLL a d).toNNReal
  have hwstar : (wstar : ℝ) = wLL a d := Real.coe_toNNReal _ hwLL_pos.le
  let σ : SSProfile := ⟨wstar, wstar, resp1, price2, resp2⟩
  have hsing_wLL : invSingle a d h (wLL a d) ≤ 0 := by
    rw [invSingle_eq_mul_wcrit a d h (wLL a d) hd0 hd1, wcrit_eq_wLL_sub a d h hd0 hd1]
    have : wLL a d - (h - hSSNI a d) - wLL a d = -(h - hSSNI a d) := by ring
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hdevA : ∀ wA : ℝ, 0 ≤ wA →
      wA * (q2EC2 a d (fun _ => 0) (pair wA (wLL a d)) .A + invStar a d h wA (wLL a d) .A) +
        profit2FOC a d (invStar a d h wA (wLL a d) .A) (invStar a d h wA (wLL a d) .B) ≤
      wLL a d * s1EC6 a d (wLL a d) (wLL a d) + profit2FOC a d 0 0 := by
    intro wA hwA
    have hwLL_lt : wLL a d < a * (1 - d) := by
      unfold wLL
      have : a * (1 - d) - a * ((1 - d) / (2 - d)) = a * (1 - d) ^ 2 / (2 - d) := by field_simp [h2m.ne']; ring
      linarith [show 0 < a * (1 - d) ^ 2 / (2 - d) by positivity]
    have hwbB : wLL a d ≤ a * (1 - d) + d * wA := by linarith [mul_nonneg hd0 hwA]
    have hquad_s1 : ∀ x : ℝ, x * s1EC6 a d x (wLL a d) ≤ wLL a d * s1EC6 a d (wLL a d) (wLL a d) := fun x => by
      have hid : wLL a d * s1EC6 a d (wLL a d) (wLL a d) - x * s1EC6 a d x (wLL a d) =
          (x - wLL a d) ^ 2 / (2 * (1 - d ^ 2)) := by
        unfold s1EC6 wLL; field_simp [h1d2.ne', h2m.ne']; ring
      linarith [show 0 ≤ (x - wLL a d) ^ 2 / (2 * (1 - d ^ 2)) by positivity]
    have hs1_le_wLL : wA * q2EC2 a d (fun _ => 0) (pair wA (wLL a d)) .A ≤
        wLL a d * s1EC6 a d (wLL a d) (wLL a d) := by
      unfold q2EC2 wbar2 what2; simp only [pair, Product.other, mul_zero, sub_zero, add_zero]
      split_ifs with h1 h2
      · exact hquad_s1 wA
      · linarith [h2.2]
      · rw [mul_zero]; have h0 := hquad_s1 0; simp only [zero_mul] at h0; exact h0
    rw [invStar_of_invSingleB_nonpos ha hd0 hd1 hh hwA hwLL_pos.le hsing_wLL]
    split_ifs with hA
    · simp only [pair, add_zero]; linarith [hs1_le_wLL]
    · push Not at hA
      simp only [pair]
      have hwA_lt_crit : wA < wcrit a d h := by
        rw [invSingle_eq_mul_wcrit a d h wA hd0 hd1] at hA
        have : 0 < wcrit a d h - wA := pos_of_mul_pos_right hA (by positivity)
        linarith
      have hcrit_le : wcrit a d h ≤ wLL a d := by rw [wcrit_eq_wLL_sub a d h hd0 hd1]; linarith
      have hwbA : wA ≤ a * (1 - d) + d * wLL a d := by linarith [mul_nonneg hd0 hwLL_pos.le]
      have hs1_eq : q2EC2 a d (fun _ => 0) (pair wA (wLL a d)) .A = s1EC6 a d wA (wLL a d) := by
        unfold q2EC2 wbar2 s1EC6; simp only [pair, Product.other, mul_zero, sub_zero]
        rw [if_pos ⟨hwbA, hwbB⟩]
      rw [hs1_eq]
      change PA a d h wA (wLL a d) ≤ wLL a d * s1EC6 a d (wLL a d) (wLL a d) + profit2FOC a d 0 0
      have hPA_crit : PA a d h (wcrit a d h) (wLL a d) =
          wcrit a d h * s1EC6 a d (wcrit a d h) (wLL a d) + profit2FOC a d 0 0 := by
        unfold PA
        have h0 : invSingle a d h (wcrit a d h) = 0 := by
          rw [invSingle_eq_mul_wcrit a d h (wcrit a d h) hd0 hd1, sub_self, mul_zero]
        rw [h0, add_zero]
      have htay := PA_taylor a d h (wcrit a d h) (wLL a d) (wA - wcrit a d h) hd0 hd1
      rw [show wcrit a d h + (wA - wcrit a d h) = wA by ring] at htay
      have hdPA := dPA_at_wcrit_wLL ha hd0 hd1 hh
      have hK := Ksingle_pos hd0 hd1
      have hterm1 : dPA a d h (wcrit a d h) (wLL a d) * (wA - wcrit a d h) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hdPA (by linarith)
      have hterm2 : 0 ≤ Ksingle d * (wA - wcrit a d h) ^ 2 := by positivity
      linarith [hquad_s1 (wcrit a d h)]
  have hpay_base : ∀ i, σ.payoff i wstar wstar = wLL a d * s1EC6 a d (wLL a d) (wLL a d) + profit2FOC a d 0 0 := by
    intro i
    have hnn_wLL : Nonneg (pair (wLL a d) (wLL a d)) := fun j => by cases j <;> exact hwLL_pos.le
    have h1b_eq := h1b (pair (wLL a d) (wLL a d)) hnn_wLL
    have h2_eq := stage2_outcome_eq ha hd0 hd1 h2b h2a (fun j => (h1b_eq.1 j).2)
    have hinv0 : (resp1 (pair (wLL a d) (wLL a d))).inv = pair 0 0 := by
      dsimp only [resp1]; rw [if_pos hnn_wLL]; dsimp only [pair]
      rw [invStar_of_invSingleB_nonpos ha hd0 hd1 hh hwLL_pos.le hwLL_pos.le hsing_wLL, if_pos hsing_wLL]
    have hwb : wLL a d ≤ a * (1 - d) + d * wLL a d := by
      have : a * (1 - d) + d * wLL a d - wLL a d = a * (1 - d) / (2 - d) := by
        unfold wLL; field_simp [h2m.ne']; ring
      linarith [show 0 < a * (1 - d) / (2 - d) by positivity]
    have hs1_eq : (resp1 (pair (wLL a d) (wLL a d))).s1 i = s1EC6 a d (wLL a d) (wLL a d) := by
      dsimp only [resp1]; rw [if_pos hnn_wLL]; dsimp only
      unfold q2EC2 wbar2 s1EC6; cases i <;> simp only [pair, Product.other, mul_zero, sub_zero] <;>
        rw [if_pos ⟨hwb, hwb⟩]
    have hstar0 := invStar_spec ha hd0 hd1 hh hwLL_pos.le hwLL_pos.le
    rw [invStar_of_invSingleB_nonpos ha hd0 hd1 hh hwLL_pos.le hwLL_pos.le hsing_wLL, if_pos hsing_wLL] at hstar0
    unfold SSProfile.payoff supplierProfit pricesAfter planAfter Plan.q1; simp only [σ, hwstar]
    rw [h2_eq.2.1 i, hs1_eq, hinv0]
    cases i
    · simp only [pair, add_zero]; rw [hstar0.2.2.2.1]; rfl
    · simp only [pair, add_zero]; rw [hstar0.2.2.2.2]; rfl
  have hNash : CompetingChains.Cournot.IsPureNash (σ.payoff .A) (σ.payoff .B) wstar wstar := by
    constructor
    · intro yA; rw [hpay_base .A]
      have hw_nn : Nonneg (pair (yA : ℝ) (wLL a d)) := fun j => by cases j <;> [exact NNReal.coe_nonneg _; exact hwLL_pos.le]
      have h1b_y := h1b _ hw_nn
      have h2_y := stage2_outcome_eq ha hd0 hd1 h2b h2a (fun j => (h1b_y.1 j).2)
      have hstar_y := invStar_spec ha hd0 hd1 hh (NNReal.coe_nonneg yA) hwLL_pos.le
      unfold SSProfile.payoff supplierProfit pricesAfter planAfter Plan.q1; simp only [σ, hwstar]
      rw [h2_y.2.1 .A]
      simp only [resp1, if_pos hw_nn, pair]
      rw [hstar_y.2.2.2.1]
      exact hdevA (yA : ℝ) (NNReal.coe_nonneg yA)
    · intro yB; rw [hpay_base .B]
      have hw_nn : Nonneg (pair (wLL a d) (yB : ℝ)) := fun j => by cases j <;> [exact hwLL_pos.le; exact NNReal.coe_nonneg _]
      have h1b_y := h1b _ hw_nn
      have h2_y := stage2_outcome_eq ha hd0 hd1 h2b h2a (fun j => (h1b_y.1 j).2)
      have hstar_y := invStar_spec ha hd0 hd1 hh hwLL_pos.le (NNReal.coe_nonneg yB)
      have hinv_sym : invStar a d h (wLL a d) (yB : ℝ) .B = invStar a d h (yB : ℝ) (wLL a d) .A ∧
          invStar a d h (wLL a d) (yB : ℝ) .A = invStar a d h (yB : ℝ) (wLL a d) .B := by
        rw [invStar_of_invSingleB_nonpos ha hd0 hd1 hh (NNReal.coe_nonneg yB) hwLL_pos.le hsing_wLL]
        have huniq := invStar_spec ha hd0 hd1 hh hwLL_pos.le (NNReal.coe_nonneg yB)
        split_ifs with hB
        · have hIbar0_pos : 0 < Ibar a d 0 := by unfold Ibar; simp only [mul_zero, sub_zero]; positivity
          have hC : 0 < Ccoef d := by unfold Ccoef; positivity
          have hu := unique_GActual_max_of_KKT (h := h) (w1 := pair (wLL a d) (yB : ℝ)) hd0 hd1
            hIbar0_pos.le hIbar0_pos.le
            (by simp only [pair, mul_zero, sub_zero]; linarith [grad_at_invSingle a d h (wLL a d) hd0 hd1, mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 * Ccoef d) hsing_wLL])
            (by simp only [pair, mul_zero, sub_zero]; linarith [grad_at_invSingle a d h (yB : ℝ) hd0 hd1, mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 * Ccoef d) hB])
            (by ring) (by ring)
          have heq := (hu _ huniq.1).2 (le_antisymm (hu _ huniq.1).1
            (huniq.2.2.1 (pair 0 0) (fun i => by cases i <;> exact le_rfl)).1)
          rw [heq]; exact ⟨rfl, rfl⟩
        · push Not at hB
          have hIbar0_pos : 0 < Ibar a d 0 := by unfold Ibar; simp only [mul_zero, sub_zero]; positivity
          have hltB := invSingle_lt_Ibar0 ha hd0 hd1 hh (NNReal.coe_nonneg yB)
          have h0lt : 0 < Ibar a d (invSingle a d h (yB : ℝ)) := by
            have : Ibar a d (invSingle a d h (yB : ℝ)) = Ibar a d 0 - (d / 2) * invSingle a d h (yB : ℝ) := by unfold Ibar; ring
            nlinarith
          have hC : 0 < Ccoef d := by unfold Ccoef; positivity
          have hM : 0 ≤ Mcoef d := by
            have : 0 < 8 - d ^ 2 := by nlinarith
            unfold Mcoef; positivity
          have hu := unique_GActual_max_of_KKT (h := h) (w1 := pair (wLL a d) (yB : ℝ)) hd0 hd1
            h0lt.le hltB.le
            (by simp only [pair, mul_zero, sub_zero]
                linarith [grad_at_invSingle a d h (wLL a d) hd0 hd1,
                  mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 * Ccoef d) hsing_wLL,
                  mul_nonneg hM hB.le])
            (by simp only [pair, mul_zero, sub_zero]; rw [grad_at_invSingle a d h (yB : ℝ) hd0 hd1])
            (by ring)
            (by simp only [pair, mul_zero, sub_zero]; rw [grad_at_invSingle a d h (yB : ℝ) hd0 hd1, zero_mul])
          have heq := (hu _ huniq.1).2 (le_antisymm (hu _ huniq.1).1
            (huniq.2.2.1 (pair 0 (invSingle a d h (yB : ℝ))) (fun i => by cases i <;> [exact le_rfl; exact hB.le])).1)
          rw [heq]; exact ⟨rfl, rfl⟩
      have hs1_swap : q2EC2 a d (fun _ => 0) (pair (wLL a d) (yB : ℝ)) .B =
          q2EC2 a d (fun _ => 0) (pair (yB : ℝ) (wLL a d)) .A := by
        unfold q2EC2 wbar2 what2 pair; simp only [Product.other]; rfl
      unfold SSProfile.payoff supplierProfit pricesAfter planAfter Plan.q1; simp only [σ, hwstar]
      rw [h2_y.2.1 .B]
      simp only [resp1, if_pos hw_nn, pair]
      rw [hstar_y.2.2.2.2, hs1_swap, hinv_sym.1, hinv_sym.2]
      exact hdevA (yB : ℝ) (NNReal.coe_nonneg yB)
  have hSPE : σ.IsSPE a d h := ⟨h2b, h2a, h1b, hNash⟩
  have hwLL_eq : wLL a d = a * (1 - d) / (2 - d) := by unfold wLL; ring
  exact ⟨σ, hSPE, by rw [show (σ.w1A : ℝ) = wLL a d from hwstar, hwLL_eq],
    by rw [show (σ.w1B : ℝ) = wLL a d from hwstar, hwLL_eq],
    matchesSSNI_of_prices ha hd0 hd1 hh hSPE hwstar hwstar⟩

/-! ### 6. Part 2 — Uniqueness of SSNI SPE for `h > hSSI a d` -/

lemma invStar_symm {a d h wA wB : ℝ} (_ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (_hh : hSSNI a d ≤ h) (_hwA : 0 ≤ wA) (_hwB : 0 ≤ wB) :
    invStar a d h wB wA .A = invStar a d h wA wB .B ∧
    invStar a d h wB wA .B = invStar a d h wA wB .A := by
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  have h8d2 : 0 < 8 - d ^ 2 := by nlinarith
  have hnot_both : ¬ ((invFOC a d h wA wB < 0 ∧ 0 ≤ invSingle a d h wB) ∧
      (invFOC a d h wB wA < 0 ∧ 0 ≤ invSingle a d h wA)) := by
    rintro ⟨⟨hFA, hsB⟩, ⟨hFB, _⟩⟩
    have hrel := invFOC_add_mul_eq_invSingle a d h wB wA hd0 hd1
    have : 0 ≤ d * (8 - d ^ 2) / (12 - d ^ 2) := by positivity
    nlinarith
  unfold invStar invStarPair; simp only [pair]
  by_cases h1 : 0 ≤ invFOC a d h wA wB ∧ 0 ≤ invFOC a d h wB wA
  · rw [if_pos ⟨h1.2, h1.1⟩, if_pos h1]; exact ⟨rfl, rfl⟩
  · rw [if_neg (fun h' => h1 ⟨h'.2, h'.1⟩), if_neg h1]
    by_cases h2 : invFOC a d h wA wB < 0 ∧ 0 ≤ invSingle a d h wB
    · have h3 : ¬(invFOC a d h wB wA < 0 ∧ 0 ≤ invSingle a d h wA) := fun h' => hnot_both ⟨h2, h'⟩
      rw [if_neg h3, if_pos h2, if_pos h2]; exact ⟨rfl, rfl⟩
    · by_cases h3 : invFOC a d h wB wA < 0 ∧ 0 ≤ invSingle a d h wA
      · rw [if_pos h3, if_neg h2, if_pos h3]; exact ⟨rfl, rfl⟩
      · rw [if_neg h3, if_neg h2, if_neg h2, if_neg h3]; exact ⟨rfl, rfl⟩

/-- Case 4: Any SPE with zero equilibrium inventory has `wA = wB = wLL`. -/
lemma unique_zero_inv_SPE {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh : hSSNI a d < h) {σ : SSProfile} (hσ : σ.IsSPE a d h)
    (hsA : invSingle a d h (σ.w1A : ℝ) ≤ 0) (hsB : invSingle a d h (σ.w1B : ℝ) ≤ 0) :
    (σ.w1A : ℝ) = wLL a d ∧ (σ.w1B : ℝ) = wLL a d := by
  have h1m : 0 < 1 - d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h2m : 0 < 2 - d := by linarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  set wA : ℝ := (σ.w1A : ℝ)
  set wB : ℝ := (σ.w1B : ℝ)
  have hwA : 0 ≤ wA := NNReal.coe_nonneg _
  have hwB : 0 ≤ wB := NNReal.coe_nonneg _
  have hwA_ge : wcrit a d h ≤ wA := by
    rw [invSingle_eq_mul_wcrit a d h wA hd0 hd1] at hsA
    have : wcrit a d h - wA ≤ 0 := nonpos_of_mul_nonpos_right hsA (by positivity)
    linarith
  have hwB_ge : wcrit a d h ≤ wB := by
    rw [invSingle_eq_mul_wcrit a d h wB hd0 hd1] at hsB
    have : wcrit a d h - wB ≤ 0 := nonpos_of_mul_nonpos_right hsB (by positivity)
    linarith
  have hcrit_lt_wLL : wcrit a d h < wLL a d := by rw [wcrit_eq_wLL_sub a d h hd0 hd1]; linarith
  have hwLL_le_half : wLL a d ≤ a / 2 := by
    unfold wLL
    have : a / 2 - a * ((1 - d) / (2 - d)) = a * d / (2 * (2 - d)) := by field_simp [h2m.ne']; ring
    linarith [show 0 ≤ a * d / (2 * (2 - d)) by positivity]
  have hbr_gt_crit : ∀ w, wcrit a d h ≤ w → wcrit a d h < br1 a d w := fun w hw => by
    have hid : br1 a d w - wcrit a d h =
        (2 - d) / 2 * (h - hSSNI a d) + d / 2 * (w - wcrit a d h) := by
      unfold br1; rw [wcrit_eq_wLL_sub a d h hd0 hd1]; unfold wLL; field_simp [h2m.ne']; ring
    have h1 : 0 < (2 - d) / 2 * (h - hSSNI a d) := by
      have : 0 < h - hSSNI a d := by linarith
      positivity
    have h2 : 0 ≤ d / 2 * (w - wcrit a d h) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hpay0_A : ∀ yA : ℝ, 0 ≤ yA → wcrit a d h ≤ yA →
      yA * q2EC2 a d (fun _ => 0) (pair yA wB) .A ≤ wA * q2EC2 a d (fun _ => 0) (pair wA wB) .A := by
    intro yA hyA hycrit
    have hle := hσ.2.2.2.1 yA.toNNReal
    have hpe1 := (payoff_eq_explicit ha hd0 hd1 hh.le hσ yA.toNNReal σ.w1B).1
    have hpe2 := (payoff_eq_explicit ha hd0 hd1 hh.le hσ σ.w1A σ.w1B).1
    rw [Real.coe_toNNReal _ hyA] at hpe1
    have hsyA : invSingle a d h yA ≤ 0 := by
      rw [invSingle_eq_mul_wcrit a d h yA hd0 hd1]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    rw [invStar_of_invSingleB_nonpos ha hd0 hd1 hh.le hyA hwB hsB, if_pos hsyA] at hpe1
    rw [invStar_of_invSingleB_nonpos ha hd0 hd1 hh.le hwA hwB hsB, if_pos hsA] at hpe2
    simp only [pair, add_zero] at hpe1 hpe2
    linarith
  have hpay0_B : ∀ yB : ℝ, 0 ≤ yB → wcrit a d h ≤ yB →
      yB * q2EC2 a d (fun _ => 0) (pair wA yB) .B ≤ wB * q2EC2 a d (fun _ => 0) (pair wA wB) .B := by
    intro yB hyB hycrit
    have hle := hσ.2.2.2.2 yB.toNNReal
    have hpe1 := (payoff_eq_explicit ha hd0 hd1 hh.le hσ σ.w1A yB.toNNReal).2
    have hpe2 := (payoff_eq_explicit ha hd0 hd1 hh.le hσ σ.w1A σ.w1B).2
    rw [Real.coe_toNNReal _ hyB] at hpe1
    have hsyB : invSingle a d h yB ≤ 0 := by
      rw [invSingle_eq_mul_wcrit a d h yB hd0 hd1]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hsym1 := invStar_symm ha hd0 hd1 hh.le hwA hyB
    have hsym2 := invStar_symm ha hd0 hd1 hh.le hwA hwB
    rw [hsym1.1.symm, hsym1.2.symm, invStar_of_invSingleB_nonpos ha hd0 hd1 hh.le hyB hwA hsA, if_pos hsyB] at hpe1
    rw [hsym2.1.symm, hsym2.2.symm, invStar_of_invSingleB_nonpos ha hd0 hd1 hh.le hwB hwA hsA, if_pos hsB] at hpe2
    simp only [pair, add_zero] at hpe1 hpe2
    linarith
  have hpos_q : ∀ (x y : ℝ), 0 ≤ x → 0 ≤ y → wcrit a d h ≤ y →
      (∀ z : ℝ, 0 ≤ z → wcrit a d h ≤ z → z * q2EC2 a d (fun _ => 0) (pair z y) .A ≤ x * q2EC2 a d (fun _ => 0) (pair x y) .A) →
      0 < q2EC2 a d (fun _ => 0) (pair x y) .A := by
    intro x y hx hy hyc hopt
    set z := min (br1 a d y) (a / 2)
    have hz_pos : 0 < z := lt_min (by unfold br1; nlinarith) (by linarith)
    have hz_crit : wcrit a d h < z := lt_min (hbr_gt_crit y hyc) (by linarith)
    have hqz_pos : 0 < q2EC2 a d (fun _ => 0) (pair z y) .A := by
      unfold q2EC2 wbar2 what2; simp only [pair, Product.other, mul_zero, sub_zero, add_zero]
      by_cases hyz : y ≤ a * (1 - d) + d * z
      · have hzy : z < a * (1 - d) + d * y := by
          have : z ≤ br1 a d y := min_le_left _ _
          unfold br1 at this; nlinarith
        rw [if_pos ⟨hzy.le, hyz⟩]; exact div_pos (by linarith) (by positivity)
      · push Not at hyz
        have hza : z < a := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        rw [if_neg (fun h' => by linarith [h'.2]), if_pos ⟨hza.le, hyz⟩]; linarith
    have hle := hopt z hz_pos.le hz_crit.le
    have hprod : 0 < x * q2EC2 a d (fun _ => 0) (pair x y) .A := lt_of_lt_of_le (mul_pos hz_pos hqz_pos) hle
    exact pos_of_mul_pos_right hprod hx
  have hqA_pos : 0 < q2EC2 a d (fun _ => 0) (pair wA wB) .A := hpos_q wA wB hwA hwB hwB_ge hpay0_A
  have hqB_pos : 0 < q2EC2 a d (fun _ => 0) (pair wA wB) .B := by
    have hswap : ∀ z : ℝ, q2EC2 a d (fun _ => 0) (pair z wA) .A = q2EC2 a d (fun _ => 0) (pair wA z) .B := fun z => by
      unfold q2EC2 wbar2 what2 pair; simp only [Product.other]; rfl
    rw [← hswap wB]
    exact hpos_q wB wA hwB hwA hwA_ge (fun z hz hzc => by rw [hswap z, hswap wB]; exact hpay0_B z hz hzc)
  have hstrict : wA < a * (1 - d) + d * wB ∧ wB < a * (1 - d) + d * wA := by
    have hnotA : ¬ (a * (1 - d) + d * wB ≤ wA) := by
      intro hge
      by_cases hB : wB ≤ a * (1 - d) + d * wA
      · unfold q2EC2 wbar2 what2 at hqA_pos; simp only [pair, Product.other, mul_zero, sub_zero, add_zero] at hqA_pos
        split_ifs at hqA_pos with h1 h2
        · have : a * (1 - d) - wA + d * wB ≤ 0 := by linarith
          have := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * (1 - d ^ 2))).mp hqA_pos
          linarith
        · linarith [h2.2]
        · linarith
      · push Not at hB
        have hsum : 2 * a < wA + wB := by nlinarith
        rcases le_or_gt wA a with hAa | hAa
        · have hBa : a < wB := by linarith
          unfold q2EC2 wbar2 what2 at hqB_pos; simp only [pair, Product.other, mul_zero, sub_zero, add_zero] at hqB_pos
          rw [if_neg (fun h' => by linarith [h'.1]), if_neg (fun h' => by linarith [h'.1])] at hqB_pos
          linarith
        · unfold q2EC2 wbar2 what2 at hqA_pos; simp only [pair, Product.other, mul_zero, sub_zero, add_zero] at hqA_pos
          rw [if_neg (fun h' => by linarith [h'.2]), if_neg (fun h' => by linarith [h'.1])] at hqA_pos
          linarith
    have hnotB : ¬ (a * (1 - d) + d * wA ≤ wB) := by
      intro hge
      have hA : wA < a * (1 - d) + d * wB := not_le.mp hnotA
      unfold q2EC2 wbar2 what2 at hqB_pos; simp only [pair, Product.other, mul_zero, sub_zero, add_zero] at hqB_pos
      split_ifs at hqB_pos with h1 h2
      · have : a * (1 - d) - wB + d * wA ≤ 0 := by linarith
        have := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * (1 - d ^ 2))).mp hqB_pos
        linarith
      · linarith [h2.2]
      · linarith
    exact ⟨not_le.mp hnotA, not_le.mp hnotB⟩
  have hbr_eq : ∀ (x y : ℝ), 0 ≤ x → 0 ≤ y → wcrit a d h ≤ x → wcrit a d h ≤ y →
      x < a * (1 - d) + d * y → y < a * (1 - d) + d * x →
      (∀ z : ℝ, 0 ≤ z → wcrit a d h ≤ z → z * q2EC2 a d (fun _ => 0) (pair z y) .A ≤ x * q2EC2 a d (fun _ => 0) (pair x y) .A) →
      x = br1 a d y := by
    intro x y hx hy hxc hyc hxy hyx hopt
    have hbase : q2EC2 a d (fun _ => 0) (pair x y) .A = s1EC6 a d x y := by
      unfold q2EC2 wbar2 s1EC6; simp only [pair, Product.other, mul_zero, sub_zero]; rw [if_pos ⟨hxy.le, hyx.le⟩]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set eps := min ((br1 a d y - x) / 2) ((a * (1 - d) + d * y - x) / 2)
      have heps : 0 < eps := lt_min (by linarith) (by linarith)
      have hz_xy : x + eps ≤ a * (1 - d) + d * y := by linarith [min_le_right ((br1 a d y - x) / 2) ((a * (1 - d) + d * y - x) / 2)]
      have hz_yx : y ≤ a * (1 - d) + d * (x + eps) := by nlinarith
      have hqz : q2EC2 a d (fun _ => 0) (pair (x + eps) y) .A = s1EC6 a d (x + eps) y := by
        unfold q2EC2 wbar2 s1EC6; simp only [pair, Product.other, mul_zero, sub_zero]; rw [if_pos ⟨hz_xy, hz_yx⟩]
      have hdiff : (x + eps) * s1EC6 a d (x + eps) y - x * s1EC6 a d x y =
          eps * (2 * br1 a d y - 2 * x - eps) / (2 * (1 - d ^ 2)) := by
        unfold s1EC6 br1; field_simp [h1d2.ne']; ring
      have hpos : 0 < eps * (2 * br1 a d y - 2 * x - eps) / (2 * (1 - d ^ 2)) := by
        have : eps ≤ (br1 a d y - x) / 2 := min_le_left _ _
        have : 0 < 2 * br1 a d y - 2 * x - eps := by linarith
        positivity
      have hle := hopt (x + eps) (by linarith) (by linarith)
      rw [hqz, hbase] at hle; linarith
    · have hbr_gt := hbr_gt_crit y hyc
      set eps := min ((x - br1 a d y) / 2) ((a * (1 - d) + d * x - y) / 2)
      have heps : 0 < eps := lt_min (by linarith) (by linarith)
      have heps1 : eps ≤ (x - br1 a d y) / 2 := min_le_left _ _
      have heps2 : eps ≤ (a * (1 - d) + d * x - y) / 2 := min_le_right _ _
      have hz_crit : wcrit a d h ≤ x - eps := by linarith
      have hz_nn : 0 ≤ x - eps := by have : 0 < br1 a d y := by unfold br1; nlinarith
                                     linarith
      have hz_xy : x - eps ≤ a * (1 - d) + d * y := by linarith
      have hz_yx : y ≤ a * (1 - d) + d * (x - eps) := by nlinarith
      have hqz : q2EC2 a d (fun _ => 0) (pair (x - eps) y) .A = s1EC6 a d (x - eps) y := by
        unfold q2EC2 wbar2 s1EC6; simp only [pair, Product.other, mul_zero, sub_zero]; rw [if_pos ⟨hz_xy, hz_yx⟩]
      have hdiff : (x - eps) * s1EC6 a d (x - eps) y - x * s1EC6 a d x y =
          eps * (2 * x - 2 * br1 a d y - eps) / (2 * (1 - d ^ 2)) := by
        unfold s1EC6 br1; field_simp [h1d2.ne']; ring
      have hpos : 0 < eps * (2 * x - 2 * br1 a d y - eps) / (2 * (1 - d ^ 2)) := by
        have : 0 < 2 * x - 2 * br1 a d y - eps := by linarith
        positivity
      have hle := hopt (x - eps) hz_nn hz_crit
      rw [hqz, hbase] at hle; linarith
  have hwA_br : wA = br1 a d wB := hbr_eq wA wB hwA hwB hwA_ge hwB_ge hstrict.1 hstrict.2 hpay0_A
  have hwB_br : wB = br1 a d wA := by
    have hswap : ∀ z : ℝ, q2EC2 a d (fun _ => 0) (pair z wA) .A = q2EC2 a d (fun _ => 0) (pair wA z) .B := fun z => by
      unfold q2EC2 wbar2 what2 pair; simp only [Product.other]; rfl
    exact hbr_eq wB wA hwB hwA hwB_ge hwA_ge hstrict.2 hstrict.1
      (fun z hz hzc => by rw [hswap z, hswap wB]; exact hpay0_B z hz hzc)
  unfold br1 at hwA_br hwB_br
  have hsum : wA + wB = 2 * wLL a d := by
    unfold wLL; field_simp [h2m.ne']; linarith
  have hdiff : wA - wB = 0 := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Helper for Case 3: in a single-A-inventory SPE, supplier B must play `br1(wA)`. -/
lemma br1_of_singleA_SPE {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh : hSSNI a d < h) {σ : SSProfile} (hσ : σ.IsSPE a d h)
    (hA_pos : 0 < invSingle a d h (σ.w1A : ℝ)) (hB_le : invFOC a d h (σ.w1B : ℝ) (σ.w1A : ℝ) ≤ 0) :
    (σ.w1B : ℝ) = br1 a d (σ.w1A : ℝ) ∧ invFOC a d h (br1 a d (σ.w1A : ℝ)) (σ.w1A : ℝ) < 0 := by
  have h1m : 0 < 1 - d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h2m : 0 < 2 - d := by linarith
  have h3p : 0 < 3 + d := by linarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h9d2 : 0 < 9 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  set wA : ℝ := (σ.w1A : ℝ)
  set wB : ℝ := (σ.w1B : ℝ)
  have hwA : 0 ≤ wA := NNReal.coe_nonneg _
  have hwB : 0 ≤ wB := NNReal.coe_nonneg _
  have hwA_lt_crit : wA < wcrit a d h := by
    rw [invSingle_eq_mul_wcrit a d h wA hd0 hd1] at hA_pos
    have : 0 < wcrit a d h - wA := pos_of_mul_pos_right hA_pos (by positivity)
    linarith
  have hwA_lt_a1d : wA < a * (1 - d) := by
    have h1 : wcrit a d h < wLL a d := by rw [wcrit_eq_wLL_sub a d h hd0 hd1]; linarith
    have h2 : wLL a d < a * (1 - d) := by
      unfold wLL
      have : a * (1 - d) - a * ((1 - d) / (2 - d)) = a * (1 - d) ^ 2 / (2 - d) := by field_simp [h2m.ne']; ring
      linarith [show 0 < a * (1 - d) ^ 2 / (2 - d) by positivity]
    linarith
  have hinvB_br : invFOC a d h (br1 a d wA) wA < 0 := by
    have hid : 2 * (9 - d ^ 2) * (1 - d ^ 2) * invFOC a d h (br1 a d wA) wA =
        -((3 + d) * (2 - d) ^ 2 + d * (4 - d ^ 2) / 2) * (h - hSSNI a d) -
        d * (4 - d ^ 2) / 2 * (wcrit a d h - wA) := by
      unfold invFOC br1 wcrit Lcoef hSSNI
      field_simp [h1d2.ne', h2m.ne', (show 3 - d ≠ 0 by linarith), h9d2.ne']; ring
    have h1 : 0 < ((3 + d) * (2 - d) ^ 2 + d * (4 - d ^ 2) / 2) * (h - hSSNI a d) := by
      have : 0 < h - hSSNI a d := by linarith
      positivity
    have h2 : 0 ≤ d * (4 - d ^ 2) / 2 * (wcrit a d h - wA) := by
      have : 0 < wcrit a d h - wA := by linarith
      positivity
    have hneg : 2 * (9 - d ^ 2) * (1 - d ^ 2) * invFOC a d h (br1 a d wA) wA < 0 := by linarith
    exact neg_of_mul_neg_right hneg (by positivity)
  have hbr_pos : 0 < br1 a d wA := by unfold br1; nlinarith
  refine ⟨?_, hinvB_br⟩
  have hle := hσ.2.2.2.2 (br1 a d wA).toNNReal
  have hpe1 := (payoff_eq_explicit ha hd0 hd1 hh.le hσ σ.w1A (br1 a d wA).toNNReal).2
  have hpe2 := (payoff_eq_explicit ha hd0 hd1 hh.le hσ σ.w1A σ.w1B).2
  rw [Real.coe_toNNReal _ hbr_pos.le] at hpe1
  rw [invStar_of_singleA ha hd0 hd1 hh.le hwA hbr_pos.le hA_pos.le hinvB_br.le] at hpe1
  rw [invStar_of_singleA ha hd0 hd1 hh.le hwA hwB hA_pos.le hB_le] at hpe2
  simp only [pair, add_zero] at hpe1 hpe2
  have hbr_s1 : q2EC2 a d (fun _ => 0) (pair wA (br1 a d wA)) .B = s1EC6 a d (br1 a d wA) wA := by
    unfold q2EC2 wbar2 s1EC6; simp only [pair, Product.other, mul_zero, sub_zero]
    have h1 : br1 a d wA ≤ a * (1 - d) + d * wA := by unfold br1; nlinarith
    have h2 : wA ≤ a * (1 - d) + d * br1 a d wA := by linarith [mul_nonneg hd0 hbr_pos.le]
    rw [if_pos ⟨h1, h2⟩]
  rw [hbr_s1] at hpe1
  by_contra hne
  have hstrict_s1 : wB * q2EC2 a d (fun _ => 0) (pair wA wB) .B <
      br1 a d wA * s1EC6 a d (br1 a d wA) wA := by
    unfold q2EC2 wbar2 what2; simp only [pair, Product.other, mul_zero, sub_zero, add_zero]
    split_ifs with h1 h2
    · have hid : br1 a d wA * s1EC6 a d (br1 a d wA) wA - wB * s1EC6 a d wB wA =
          (wB - br1 a d wA) ^ 2 / (2 * (1 - d ^ 2)) := by
        unfold s1EC6 br1; field_simp [h1d2.ne']; ring
      have hpos : 0 < (wB - br1 a d wA) ^ 2 / (2 * (1 - d ^ 2)) :=
        div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)
      have : wB * ((a * (1 - d) - wB + d * wA) / (2 * (1 - d ^ 2))) = wB * s1EC6 a d wB wA := rfl
      rw [this]; linarith
    · linarith [h2.2, mul_nonneg hd0 hwB]
    · rw [mul_zero]
      have : 0 < s1EC6 a d (br1 a d wA) wA := by
        unfold s1EC6 br1
        have : a * (1 - d) - (a * (1 - d) + d * wA) / 2 + d * wA = (a * (1 - d) + d * wA) / 2 := by ring
        rw [this]; exact div_pos (by nlinarith) (by positivity)
      exact mul_pos hbr_pos this
  linarith

/-- Case 3: No SPE has `invSingle(wA) > 0` and `invFOC(wB, wA) ≤ 0` when `h > hSSNI`. -/
lemma no_singleA_SPE {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh : hSSNI a d < h) {σ : SSProfile} (hσ : σ.IsSPE a d h)
    (hA_pos : 0 < invSingle a d h (σ.w1A : ℝ)) (hB_le : invFOC a d h (σ.w1B : ℝ) (σ.w1A : ℝ) ≤ 0) :
    False := by
  have h1m : 0 < 1 - d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h2m : 0 < 2 - d := by linarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h9d2 : 0 < 9 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  set wA : ℝ := (σ.w1A : ℝ)
  set wB : ℝ := (σ.w1B : ℝ)
  have hwA : 0 ≤ wA := NNReal.coe_nonneg _
  have hwB : 0 ≤ wB := NNReal.coe_nonneg _
  have hwA_lt_crit : wA < wcrit a d h := by
    rw [invSingle_eq_mul_wcrit a d h wA hd0 hd1] at hA_pos
    have : 0 < wcrit a d h - wA := pos_of_mul_pos_right hA_pos (by positivity)
    linarith
  have hwA_lt_a1d : wA < a * (1 - d) := by
    have h1 : wcrit a d h < wLL a d := by rw [wcrit_eq_wLL_sub a d h hd0 hd1]; linarith
    have h2 : wLL a d < a * (1 - d) := by
      unfold wLL
      have : a * (1 - d) - a * ((1 - d) / (2 - d)) = a * (1 - d) ^ 2 / (2 - d) := by field_simp [h2m.ne']; ring
      linarith [show 0 < a * (1 - d) ^ 2 / (2 - d) by positivity]
    linarith
  rcases br1_of_singleA_SPE ha hd0 hd1 hh hσ hA_pos hB_le with ⟨hwB_eq, hinvB_br⟩
  change wB = br1 a d wA at hwB_eq
  change invFOC a d h (br1 a d wA) wA < 0 at hinvB_br
  have hdPA_pos : 0 < dPA a d h wA wB := by rw [hwB_eq]; exact dPA_at_br1_pos ha hd0 hd1 hh hwA_lt_crit
  have hK_pos : 0 < Ksingle d := Ksingle_pos hd0 hd1
  have hinvB_neg : invFOC a d h wB wA < 0 := by rw [hwB_eq]; exact hinvB_br
  have hgapB : 0 < -invFOC a d h wB wA := by linarith
  set cB := (9 - d ^ 2) * (1 - d ^ 2) / 4
  have hcB : 0 < cB := by simp only [cB]; positivity
  set eps := min ((wcrit a d h - wA) / 2) (min (cB * (-invFOC a d h wB wA)) (dPA a d h wA wB / (2 * Ksingle d)))
  have heps_pos : 0 < eps := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have heps1 : eps ≤ (wcrit a d h - wA) / 2 := min_le_left _ _
  have heps2 : eps ≤ cB * (-invFOC a d h wB wA) := le_trans (min_le_right _ _) (min_le_left _ _)
  have heps3 : eps ≤ dPA a d h wA wB / (2 * Ksingle d) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hsing_eps : 0 ≤ invSingle a d h (wA + eps) := by
    rw [invSingle_eq_mul_wcrit a d h (wA + eps) hd0 hd1]
    exact mul_nonneg (by positivity) (by linarith)
  have hinvB_eps : invFOC a d h wB (wA + eps) ≤ 0 := by
    have hdiff : invFOC a d h wB (wA + eps) - invFOC a d h wB wA =
        d * (8 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) * eps := by unfold invFOC; ring
    have hcoef_le : d * (8 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) ≤ 1 / cB := by
      simp only [cB]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 2 * (9 - d ^ 2) * (1 - d ^ 2) * 4 - d * (8 - d ^ 2) * ((9 - d ^ 2) * (1 - d ^ 2)) =
          (9 - d ^ 2) * (1 - d ^ 2) * (8 - 8 * d + d ^ 3) := by ring
      have : 0 < 8 - 8 * d + d ^ 3 := by nlinarith [sq_nonneg d]
      have : 0 < (9 - d ^ 2) * (1 - d ^ 2) * (8 - 8 * d + d ^ 3) := by positivity
      linarith
    have hmul : d * (8 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) * eps ≤ -invFOC a d h wB wA := by
      calc d * (8 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) * eps
          ≤ (1 / cB) * eps := mul_le_mul_of_nonneg_right hcoef_le heps_pos.le
        _ ≤ (1 / cB) * (cB * (-invFOC a d h wB wA)) := mul_le_mul_of_nonneg_left heps2 (by positivity)
        _ = -invFOC a d h wB wA := by field_simp [hcB.ne']
    linarith
  have hle := hσ.2.2.2.1 (wA + eps).toNNReal
  have hpe1 := (payoff_eq_explicit ha hd0 hd1 hh.le hσ (wA + eps).toNNReal σ.w1B).1
  have hpe2 := (payoff_eq_explicit ha hd0 hd1 hh.le hσ σ.w1A σ.w1B).1
  rw [Real.coe_toNNReal _ (by linarith)] at hpe1
  rw [invStar_of_singleA ha hd0 hd1 hh.le (by linarith) hwB hsing_eps hinvB_eps] at hpe1
  rw [invStar_of_singleA ha hd0 hd1 hh.le hwA hwB hA_pos.le hB_le] at hpe2
  simp only [pair] at hpe1 hpe2
  have hs1_base : q2EC2 a d (fun _ => 0) (pair wA wB) .A = s1EC6 a d wA wB := by
    unfold q2EC2 wbar2 s1EC6; simp only [pair, Product.other, mul_zero, sub_zero]
    rw [if_pos ⟨by linarith [mul_nonneg hd0 hwB], by rw [hwB_eq]; unfold br1; nlinarith⟩]
  have hs1_eps : q2EC2 a d (fun _ => 0) (pair (wA + eps) wB) .A = s1EC6 a d (wA + eps) wB := by
    have h1 : wA + eps < a * (1 - d) := by
      have : wcrit a d h < wLL a d := by rw [wcrit_eq_wLL_sub a d h hd0 hd1]; linarith
      have : wLL a d < a * (1 - d) := by
        unfold wLL
        have : a * (1 - d) - a * ((1 - d) / (2 - d)) = a * (1 - d) ^ 2 / (2 - d) := by field_simp [h2m.ne']; ring
        linarith [show 0 < a * (1 - d) ^ 2 / (2 - d) by positivity]
      linarith
    unfold q2EC2 wbar2 s1EC6; simp only [pair, Product.other, mul_zero, sub_zero]
    rw [if_pos ⟨by linarith [mul_nonneg hd0 hwB], by rw [hwB_eq]; unfold br1; nlinarith⟩]
  rw [hs1_eps] at hpe1; rw [hs1_base] at hpe2
  have hPA_diff := PA_taylor a d h wA wB eps hd0 hd1
  unfold PA at hPA_diff
  have hKeps : Ksingle d * eps ≤ dPA a d h wA wB / 2 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Ksingle d)).mp heps3]
  have hpos_gain : 0 < dPA a d h wA wB * eps - Ksingle d * eps ^ 2 := by nlinarith
  linarith

/-- Helper: `PiFOC a d h < PiDev a d h` for `hSSI a d < h < hbarSS a d` (which forces `0 < d`). -/
lemma PiFOC_lt_PiDev {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh1 : hSSI a d < h) (hh2 : h < hbarSS a d) :
    PiFOC a d h < PiDev a d h := by
  have hthr := ssi_threshold a d ha hd0 hd1
  have hdpos : 0 < d := by
    rcases eq_or_lt_of_le hd0 with rfl | hp
    · have h1 : hSSNI a 0 = a / 4 := by unfold hSSNI; ring
      have h2 : hbarSS a 0 = a / 4 := by unfold hbarSS; ring
      linarith [hthr.2.2.2.2.2.2.2.2.2.1, hthr.2.2.2.2.2.2.2.2.2.2.1]
    · exact hp
  set f : ℝ → ℝ := fun t => PiFOC a d t - PiDev a d t
  have hconv : ConvexOn ℝ Set.univ f := hthr.2.2.2.2.1
  have hroot : f (hSSI a d) = 0 := hthr.2.2.2.2.2.1
  have huniq : ∀ t, t < hbarSS a d → f t = 0 → t = hSSI a d := hthr.2.2.2.2.2.2.1 hdpos
  have hderiv : deriv f (hSSI a d) < 0 := hthr.2.2.2.2.2.2.2.1 hdpos
  have hdiff_f : Differentiable ℝ f := by
    have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
    have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
    have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
    have h9d2 : 9 - d ^ 2 ≠ 0 := by nlinarith
    have h12d2 : 12 - d ^ 2 ≠ 0 := by nlinarith
    have h3m : 3 - d ≠ 0 := by linarith
    unfold f PiFOC PiDev profitSSI devProfit profit2FOC w2FOC q2FOC s1EC6 invFOC invDevB w1SSI wDev
    fun_prop
  have hcont_f : Continuous f := hdiff_f.continuous
  have hhas : HasDerivAt f (deriv f (hSSI a d)) (hSSI a d) := (hdiff_f (hSSI a d)).hasDerivAt
  have hev1 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      δ⁻¹ * (f (hSSI a d + δ) - f (hSSI a d)) < 0 := by
    simpa [smul_eq_mul] using hhas.tendsto_slope_zero_right.eventually (Iio_mem_nhds hderiv)
  have hev2 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ < h - hSSI a d :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  have hev3 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < δ := self_mem_nhdsWithin
  rcases (hev1.and (hev2.and hev3)).exists with ⟨δ, hslope, hδ_lt, hδ_pos⟩
  set t0 := hSSI a d + δ
  have ht0_lt : t0 < h := by simp only [t0]; linarith
  have ht0_gt : hSSI a d < t0 := by simp only [t0]; linarith
  have hft0_neg : f t0 < 0 := by
    rw [hroot, sub_zero] at hslope
    have hinv_pos : 0 < δ⁻¹ := inv_pos.mpr hδ_pos
    exact neg_of_mul_neg_right hslope hinv_pos.le
  by_contra hge; push Not at hge
  have hfh_nn : 0 ≤ f h := by simp only [f]; linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (f t0) (f h) := ⟨hft0_neg.le, hfh_nn⟩
  rcases intermediate_value_Icc ht0_lt.le hcont_f.continuousOn hmem with ⟨c, ⟨hc1, hc2⟩, hfc⟩
  have hc_eq := huniq c (lt_of_le_of_lt hc2 hh2) hfc
  linarith

noncomputable def Kssi (d : ℝ) : ℝ :=
  (153 - 27 * d ^ 2 + d ^ 4) / (2 * (9 - d ^ 2) ^ 2 * (1 - d ^ 2))

noncomputable def alphaSSI (d : ℝ) : ℝ :=
  (306 - 54 * d ^ 2 + 2 * d ^ 4) / (2 * (9 - d ^ 2) ^ 2 * (1 - d ^ 2))

noncomputable def betaSSI (d : ℝ) : ℝ :=
  d * (141 - 33 * d ^ 2 + 2 * d ^ 4) / (2 * (9 - d ^ 2) ^ 2 * (1 - d ^ 2))

noncomputable def dPiSSI (a d h x y : ℝ) : ℝ :=
  -alphaSSI d * (x - w1SSI a d h) + betaSSI d * (y - w1SSI a d h)

lemma profitSSI_taylor (a d h x y t : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    profitSSI a d h (x + t) y - profitSSI a d h x y = dPiSSI a d h x y * t - Kssi d * t ^ 2 := by
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  have h3m : 3 - d ≠ 0 := by linarith
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  have h9d2 : 9 - d ^ 2 ≠ 0 := by nlinarith
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  unfold profitSSI s1EC6 invFOC profit2FOC w2FOC q2FOC dPiSSI alphaSSI betaSSI Kssi w1SSI
  field_simp; unfold D; ring

lemma dPiSSI_at_zero (a d h y : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    dPiSSI a d h 0 y = s1EC6 a d 0 y + invFOC a d h 0 y +
      (6 - d ^ 2) / ((9 - d ^ 2) * (4 - d ^ 2)) * 4 * (Ibar a d (invFOC a d h y 0) - invFOC a d h 0 y) := by
  have h1p : 1 + d ≠ 0 := by linarith
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  have h3m : 3 - d ≠ 0 := by linarith
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  have h9d2 : 9 - d ^ 2 ≠ 0 := by nlinarith
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  unfold dPiSSI alphaSSI betaSSI s1EC6 invFOC Ibar w1SSI
  field_simp; unfold D; ring

lemma dPiSSI_eq_zero_of_local_max {a d h x y : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh_ni : hSSNI a d ≤ h) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hFx : 0 < invFOC a d h x y) (hFy : 0 < invFOC a d h y x)
    (hxy : x < wbbar1 a d y) (hyx : y < wbbar1 a d x)
    (hloc : ∀ z : ℝ, 0 ≤ z → 0 ≤ invFOC a d h z y → 0 ≤ invFOC a d h y z →
      z ≤ wbbar1 a d y → y ≤ wbbar1 a d z → profitSSI a d h z y ≤ profitSSI a d h x y) :
    dPiSSI a d h x y = 0 := by
  have h1m : 0 < 1 - d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h6d : 0 < 6 - d ^ 2 := by nlinarith
  have h8d2 : 0 < 8 - d ^ 2 := by nlinarith
  have h9d2 : 0 < 9 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  have hK_pos : 0 < Kssi d := by
    unfold Kssi; have : 0 < 153 - 27 * d ^ 2 + d ^ 4 := by nlinarith [sq_nonneg d]
    positivity
  have hdPi_le : dPiSSI a d h x y ≤ 0 := by
    by_contra hpos; push Not at hpos
    set eps := min (min ((wbbar1 a d y - x) / 2)
      (2 * (9 - d ^ 2) * (1 - d ^ 2) / (12 - d ^ 2) * invFOC a d h x y / 2))
      (dPiSSI a d h x y / (2 * Kssi d))
    have heps : 0 < eps := lt_min (lt_min (by linarith) (by positivity)) (by positivity)
    have heps1 : eps ≤ (wbbar1 a d y - x) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have heps2 : eps ≤ 2 * (9 - d ^ 2) * (1 - d ^ 2) / (12 - d ^ 2) * invFOC a d h x y / 2 :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have heps3 : eps ≤ dPiSSI a d h x y / (2 * Kssi d) := min_le_right _ _
    have hF1 : 0 ≤ invFOC a d h (x + eps) y := by
      have : invFOC a d h (x + eps) y = invFOC a d h x y - (12 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) * eps := by
        unfold invFOC; ring
      rw [this]
      have hmul : (12 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) * eps ≤ invFOC a d h x y / 2 := by
        calc (12 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) * eps
            ≤ (12 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) *
              (2 * (9 - d ^ 2) * (1 - d ^ 2) / (12 - d ^ 2) * invFOC a d h x y / 2) :=
              mul_le_mul_of_nonneg_left heps2 (by positivity)
          _ = invFOC a d h x y / 2 := by field_simp [h1d2.ne', h9d2.ne', h12d2.ne']
      linarith
    have hF2 : 0 ≤ invFOC a d h y (x + eps) := by
      have : invFOC a d h y (x + eps) = invFOC a d h y x + d * (8 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) * eps := by
        unfold invFOC; ring
      rw [this]; linarith [show 0 ≤ d * (8 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) * eps by positivity]
    have hle := hloc (x + eps) (by linarith) hF1 hF2 (by linarith) (by unfold wbbar1 at hyx ⊢; nlinarith)
    have htay := profitSSI_taylor a d h x y eps hd0 hd1
    have hKeps : Kssi d * eps ≤ dPiSSI a d h x y / 2 := by
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Kssi d)).mp heps3]
    nlinarith
  have hx_pos : 0 < x := by
    rcases eq_or_lt_of_le hx with rfl | hp
    · exfalso
      have hIstar := invStar_spec ha hd0 hd1 hh_ni le_rfl hy
      have hreg : invFOC a d h 0 y < Ibar a d (invFOC a d h y 0) := by
        have hI : invStar a d h 0 y = pair (invFOC a d h 0 y) (invFOC a d h y 0) := by
          unfold invStar invStarPair; rw [if_pos ⟨hFx.le, hFy.le⟩]
        have h1 := hIstar.2.1.1; rw [hI] at h1; exact h1
      have hdPi0 := dPiSSI_at_zero a d h y hd0 hd1
      have hs1_pos : 0 < s1EC6 a d 0 y := by unfold s1EC6; exact div_pos (by nlinarith) (by positivity)
      have hgap : 0 < Ibar a d (invFOC a d h y 0) - invFOC a d h 0 y := by linarith
      have hterm : 0 < (6 - d ^ 2) / ((9 - d ^ 2) * (4 - d ^ 2)) * 4 * (Ibar a d (invFOC a d h y 0) - invFOC a d h 0 y) := by
        positivity
      linarith
    · exact hp
  by_contra hne
  have hdPi_neg : 0 < -dPiSSI a d h x y := by have : dPiSSI a d h x y < 0 := lt_of_le_of_ne hdPi_le hne; linarith
  set cB := (9 - d ^ 2) * (1 - d ^ 2) / 4
  have hcB : 0 < cB := by simp only [cB]; positivity
  set eps := min (min (x / 2) ((wbbar1 a d x - y) / 2)) (min (cB * invFOC a d h y x) ((-dPiSSI a d h x y) / (2 * Kssi d)))
  have heps : 0 < eps := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by positivity) (by positivity))
  have heps_x : eps ≤ x / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have heps_y : eps ≤ (wbbar1 a d x - y) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have heps_F : eps ≤ cB * invFOC a d h y x := le_trans (min_le_right _ _) (min_le_left _ _)
  have heps_d : eps ≤ (-dPiSSI a d h x y) / (2 * Kssi d) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hF1 : 0 ≤ invFOC a d h (x - eps) y := by
    have : invFOC a d h (x - eps) y = invFOC a d h x y + (12 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) * eps := by
      unfold invFOC; ring
    rw [this]; linarith [show 0 ≤ (12 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) * eps by positivity]
  have hF2 : 0 ≤ invFOC a d h y (x - eps) := by
    have : invFOC a d h y (x - eps) = invFOC a d h y x - d * (8 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) * eps := by
      unfold invFOC; ring
    rw [this]
    have hcoef_le : d * (8 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) ≤ 1 / cB := by
      simp only [cB]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 2 * (9 - d ^ 2) * (1 - d ^ 2) * 4 - d * (8 - d ^ 2) * ((9 - d ^ 2) * (1 - d ^ 2)) =
          (9 - d ^ 2) * (1 - d ^ 2) * (8 - 8 * d + d ^ 3) := by ring
      have : 0 < 8 - 8 * d + d ^ 3 := by nlinarith [sq_nonneg d]
      have : 0 < (9 - d ^ 2) * (1 - d ^ 2) * (8 - 8 * d + d ^ 3) := by positivity
      linarith
    have hmul : d * (8 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) * eps ≤ invFOC a d h y x := by
      calc d * (8 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) * eps
          ≤ (1 / cB) * eps := mul_le_mul_of_nonneg_right hcoef_le heps.le
        _ ≤ (1 / cB) * (cB * invFOC a d h y x) := mul_le_mul_of_nonneg_left heps_F (by positivity)
        _ = invFOC a d h y x := by field_simp [hcB.ne']
    linarith
  have hle := hloc (x - eps) (by linarith) hF1 hF2 (by linarith) (by unfold wbbar1 at hyx heps_y ⊢; nlinarith)
  have htay := profitSSI_taylor a d h x y (-eps) hd0 hd1
  rw [show x + -eps = x - eps by ring] at htay
  have hKeps : Kssi d * eps ≤ (-dPiSSI a d h x y) / 2 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Kssi d)).mp heps_d]
  nlinarith

/-- Case 1: No SPE has `0 < invFOC(wA, wB)` and `0 < invFOC(wB, wA)` when `h > hSSI a d`. -/
lemma no_interior_inv_SPE {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh : hSSI a d < h) {σ : SSProfile} (hσ : σ.IsSPE a d h)
    (hFA : 0 < invFOC a d h (σ.w1A : ℝ) (σ.w1B : ℝ))
    (hFB : 0 < invFOC a d h (σ.w1B : ℝ) (σ.w1A : ℝ)) :
    False := by
  have hthr := ssi_threshold a d ha hd0 hd1
  have hh_ni : hSSNI a d < h := lt_of_le_of_lt hthr.2.2.2.2.2.2.2.2.2.1 hh
  have hh_pos : 0 < h := lt_trans (hSSNI_pos ha hd0 hd1) hh_ni
  have h1m : 0 < 1 - d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h2m : 0 < 2 - d := by linarith
  have h3m : 0 < 3 - d := by linarith
  have h3p : 0 < 3 + d := by linarith
  have h8d2 : 0 < 8 - d ^ 2 := by nlinarith
  have h9d2 : 0 < 9 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  have hD := D_pos hd0 hd1
  set wA : ℝ := (σ.w1A : ℝ)
  set wB : ℝ := (σ.w1B : ℝ)
  have hwA : 0 ≤ wA := NNReal.coe_nonneg _
  have hwB : 0 ≤ wB := NNReal.coe_nonneg _
  have hlt_wbbar : ∀ x y : ℝ, 0 ≤ y → 0 < invFOC a d h x y → x < wbbar1 a d y := fun x y hy hF => by
    have hid : invFOC a d h x y = ((12 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2))) * (wbarSS1 a d h y - x) := by
      unfold invFOC wbarSS1; field_simp [h1d2.ne', h3m.ne', h9d2.ne', h12d2.ne']; ring
    rw [hid] at hF
    have hlt1 : x < wbarSS1 a d h y := by linarith [pos_of_mul_pos_right hF (by positivity)]
    have hlt2 : wbarSS1 a d h y < wbbar1 a d y := by
      unfold wbarSS1 wbbar1; rw [div_lt_iff₀ h12d2]
      have : (a * (1 - d) + d * y) * (12 - d ^ 2) -
          ((3 + d) * (a * (3 - d) * (1 - d) - (2 - d) ^ 2 * h) + d * (8 - d ^ 2) * y) =
          3 * a * (1 - d) + (3 + d) * (2 - d) ^ 2 * h + 4 * d * y := by ring
      linarith [show 0 < 3 * a * (1 - d) + (3 + d) * (2 - d) ^ 2 * h + 4 * d * y by positivity]
    linarith
  have hwbA : wA < wbbar1 a d wB := hlt_wbbar wA wB hwB hFA
  have hwbB : wB < wbbar1 a d wA := hlt_wbbar wB wA hwA hFB
  have hlocA : ∀ z : ℝ, 0 ≤ z → 0 ≤ invFOC a d h z wB → 0 ≤ invFOC a d h wB z →
      z ≤ wbbar1 a d wB → wB ≤ wbbar1 a d z → profitSSI a d h z wB ≤ profitSSI a d h wA wB := by
    intro z hz hFz1 hFz2 hzB hBz
    have hle := hσ.2.2.2.1 z.toNNReal
    have hpe1 := (payoff_eq_explicit ha hd0 hd1 hh_ni.le hσ z.toNNReal σ.w1B).1
    have hpe2 := (payoff_eq_explicit ha hd0 hd1 hh_ni.le hσ σ.w1A σ.w1B).1
    rw [Real.coe_toNNReal _ hz] at hpe1
    have hI1 : invStar a d h z wB = pair (invFOC a d h z wB) (invFOC a d h wB z) := by
      unfold invStar invStarPair; rw [if_pos ⟨hFz1, hFz2⟩]
    have hI2 : invStar a d h wA wB = pair (invFOC a d h wA wB) (invFOC a d h wB wA) := by
      unfold invStar invStarPair; rw [if_pos ⟨hFA.le, hFB.le⟩]
    have hs1 : q2EC2 a d (fun _ => 0) (pair z wB) .A = s1EC6 a d z wB := by
      unfold q2EC2 wbar2 s1EC6; simp only [pair, Product.other, mul_zero, sub_zero]
      unfold wbbar1 at hzB hBz; rw [if_pos ⟨hzB, hBz⟩]
    have hs2 : q2EC2 a d (fun _ => 0) (pair wA wB) .A = s1EC6 a d wA wB := by
      unfold q2EC2 wbar2 s1EC6; simp only [pair, Product.other, mul_zero, sub_zero]
      unfold wbbar1 at hwbA hwbB; rw [if_pos ⟨hwbA.le, hwbB.le⟩]
    rw [hI1, hs1] at hpe1; rw [hI2, hs2] at hpe2
    simp only [pair] at hpe1 hpe2; unfold profitSSI; linarith
  have hlocB : ∀ z : ℝ, 0 ≤ z → 0 ≤ invFOC a d h z wA → 0 ≤ invFOC a d h wA z →
      z ≤ wbbar1 a d wA → wA ≤ wbbar1 a d z → profitSSI a d h z wA ≤ profitSSI a d h wB wA := by
    intro z hz hFz1 hFz2 hzA hAz
    have hle := hσ.2.2.2.2 z.toNNReal
    have hpe1 := (payoff_eq_explicit ha hd0 hd1 hh_ni.le hσ σ.w1A z.toNNReal).2
    have hpe2 := (payoff_eq_explicit ha hd0 hd1 hh_ni.le hσ σ.w1A σ.w1B).2
    rw [Real.coe_toNNReal _ hz] at hpe1
    have hI1 : invStar a d h wA z = pair (invFOC a d h wA z) (invFOC a d h z wA) := by
      unfold invStar invStarPair; rw [if_pos ⟨hFz2, hFz1⟩]
    have hI2 : invStar a d h wA wB = pair (invFOC a d h wA wB) (invFOC a d h wB wA) := by
      unfold invStar invStarPair; rw [if_pos ⟨hFA.le, hFB.le⟩]
    have hs1 : q2EC2 a d (fun _ => 0) (pair wA z) .B = s1EC6 a d z wA := by
      unfold q2EC2 wbar2 s1EC6; simp only [pair, Product.other, mul_zero, sub_zero]
      unfold wbbar1 at hzA hAz; rw [if_pos ⟨hzA, hAz⟩]
    have hs2 : q2EC2 a d (fun _ => 0) (pair wA wB) .B = s1EC6 a d wB wA := by
      unfold q2EC2 wbar2 s1EC6; simp only [pair, Product.other, mul_zero, sub_zero]
      unfold wbbar1 at hwbA hwbB; rw [if_pos ⟨hwbB.le, hwbA.le⟩]
    rw [hI1, hs1] at hpe1; rw [hI2, hs2] at hpe2
    simp only [pair] at hpe1 hpe2; unfold profitSSI; linarith
  have hdA : dPiSSI a d h wA wB = 0 := dPiSSI_eq_zero_of_local_max ha hd0 hd1 hh_ni.le hwA hwB hFA hFB hwbA hwbB hlocA
  have hdB : dPiSSI a d h wB wA = 0 := dPiSSI_eq_zero_of_local_max ha hd0 hd1 hh_ni.le hwB hwA hFB hFA hwbB hwbA hlocB
  have hαsubβ : 0 < alphaSSI d - betaSSI d := by
    have hid : alphaSSI d - betaSSI d = (3 + d) * D d / (2 * (9 - d ^ 2) ^ 2 * (1 - d ^ 2)) := by
      unfold alphaSSI betaSSI; field_simp [h1d2.ne', h9d2.ne']; unfold D; ring
    rw [hid]; positivity
  have hαaddβ : 0 < alphaSSI d + betaSSI d := by
    unfold alphaSSI betaSSI
    have h1 : 0 < 306 - 54 * d ^ 2 + 2 * d ^ 4 := by nlinarith [sq_nonneg d]
    have h2 : 0 ≤ d * (141 - 33 * d ^ 2 + 2 * d ^ 4) := by
      have : 0 < 141 - 33 * d ^ 2 + 2 * d ^ 4 := by nlinarith [sq_nonneg d]
      positivity
    rw [← add_div]; positivity
  have hu_add : -(alphaSSI d - betaSSI d) * ((wA - w1SSI a d h) + (wB - w1SSI a d h)) = 0 := by
    unfold dPiSSI at hdA hdB; linarith
  have hu_sub : -(alphaSSI d + betaSSI d) * ((wA - w1SSI a d h) - (wB - w1SSI a d h)) = 0 := by
    unfold dPiSSI at hdA hdB; linarith
  have hwA_eq : wA = w1SSI a d h := by
    have h1 := (mul_eq_zero.mp hu_add).resolve_left (by linarith)
    have h2 := (mul_eq_zero.mp hu_sub).resolve_left (by linarith)
    linarith
  have hwB_eq : wB = w1SSI a d h := by
    have h1 := (mul_eq_zero.mp hu_add).resolve_left (by linarith)
    have h2 := (mul_eq_zero.mp hu_sub).resolve_left (by linarith)
    linarith
  rw [hwA_eq, hwB_eq] at hFA
  have hhb : h < hbarSS a d := (hthr.1 h).mp hFA
  have hwB_bds := w1SSI_pos_and_lt ha hd0 hd1 hh_pos.le hhb.le
  -- Now deviate A to `wDev a d h` to earn `PiDev > PiFOC`
  have hwDev_gt_wbar : wbarSS1 a d h (w1SSI a d h) < wDev a d h := hthr.2.2.2.2.2.2.2.2.1 h hh
  have hwbar_gt_w1 : w1SSI a d h < wbarSS1 a d h (w1SSI a d h) := by
    have hid : invFOC a d h (w1SSI a d h) (w1SSI a d h) =
        ((12 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2))) * (wbarSS1 a d h (w1SSI a d h) - w1SSI a d h) := by
      unfold invFOC wbarSS1; field_simp [h1d2.ne', h3m.ne', h9d2.ne', h12d2.ne']; ring
    rw [hid] at hFA; linarith [pos_of_mul_pos_right hFA (by positivity)]
  have hwDev_pos : 0 < wDev a d h := by linarith [hwB_bds.1]
  have hinvA_dev_neg : invFOC a d h (wDev a d h) (w1SSI a d h) < 0 := by
    have hid : invFOC a d h (wDev a d h) (w1SSI a d h) =
        ((12 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2))) * (wbarSS1 a d h (w1SSI a d h) - wDev a d h) := by
      unfold invFOC wbarSS1; field_simp [h1d2.ne', h3m.ne', h9d2.ne', h12d2.ne']; ring
    rw [hid]; exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hinvB_dev_pos : 0 < invSingle a d h (w1SSI a d h) := by
    have hrel := invFOC_add_mul_eq_invSingle a d h (w1SSI a d h) (w1SSI a d h) hd0 hd1
    have : 0 ≤ d * (8 - d ^ 2) / (12 - d ^ 2) * invFOC a d h (w1SSI a d h) (w1SSI a d h) := by positivity
    linarith
  have hwDev_eq_half : wDev a d h = wbbar1 a d (w1SSI a d h) / 2 := by
    unfold wDev wbbar1 w1SSI
    have h2D : 204 - 2 * d * (81 - d * (9 + 2 * (4 - d) * d)) = 2 * D d := by unfold D; ring
    rw [h2D]; field_simp [hD.ne']; unfold D; ring
  have hle_dev := hσ.2.2.2.1 (wDev a d h).toNNReal
  have hpe1 := (payoff_eq_explicit ha hd0 hd1 hh_ni.le hσ (wDev a d h).toNNReal σ.w1B).1
  have hpe2 := (payoff_eq_explicit ha hd0 hd1 hh_ni.le hσ σ.w1A σ.w1B).1
  rw [Real.coe_toNNReal _ hwDev_pos.le] at hpe1
  change _ = _ at hpe1 hpe2
  have hI_dev : invStar a d h (wDev a d h) wB = pair 0 (invDevB a d h) := by
    rw [hwB_eq]
    unfold invStar invStarPair
    rw [if_neg (fun h' => by linarith [h'.1]), if_pos ⟨hinvA_dev_neg, hinvB_dev_pos.le⟩]
    rfl
  have hI_base : invStar a d h wA wB = pair (invFOC a d h (w1SSI a d h) (w1SSI a d h)) (invFOC a d h (w1SSI a d h) (w1SSI a d h)) := by
    rw [hwA_eq, hwB_eq]; unfold invStar invStarPair; rw [if_pos ⟨hFA.le, hFA.le⟩]
  have hs1_dev : q2EC2 a d (fun _ => 0) (pair (wDev a d h) wB) .A = s1EC6 a d (wDev a d h) (w1SSI a d h) := by
    rw [hwB_eq]; unfold q2EC2 wbar2 s1EC6; simp only [pair, Product.other, mul_zero, sub_zero]
    have h1 : wDev a d h ≤ a * (1 - d) + d * w1SSI a d h := by rw [hwDev_eq_half]; unfold wbbar1; nlinarith [hwB_bds.1]
    have h2 : w1SSI a d h ≤ a * (1 - d) + d * wDev a d h := by linarith [hwB_bds.2, mul_nonneg hd0 hwDev_pos.le]
    rw [if_pos ⟨h1, h2⟩]
  have hs1_base : q2EC2 a d (fun _ => 0) (pair wA wB) .A = s1EC6 a d (w1SSI a d h) (w1SSI a d h) := by
    rw [hwA_eq, hwB_eq]; unfold q2EC2 wbar2 s1EC6; simp only [pair, Product.other, mul_zero, sub_zero]
    have h1 : w1SSI a d h ≤ a * (1 - d) + d * w1SSI a d h := by linarith [hwB_bds.2, mul_nonneg hd0 hwB_bds.1.le]
    rw [if_pos ⟨h1, h1⟩]
  rw [hI_dev, hs1_dev] at hpe1
  change σ.payoff .A σ.w1A σ.w1B = wA * (q2EC2 a d (fun _ => 0) (pair wA wB) .A + invStar a d h wA wB .A) +
    profit2FOC a d (invStar a d h wA wB .A) (invStar a d h wA wB .B) at hpe2
  rw [hI_base, hs1_base, hwA_eq] at hpe2
  simp only [pair, add_zero] at hpe1 hpe2
  have hPiDev_eq : σ.payoff .A (wDev a d h).toNNReal σ.w1B = PiDev a d h := hpe1
  have hPiFOC_eq : σ.payoff .A σ.w1A σ.w1B = PiFOC a d h := hpe2
  linarith [PiFOC_lt_PiDev ha hd0 hd1 hh hhb]

/-- Swap the roles of products `A` and `B` in an `SSProfile` to reuse asymmetric lemmas. -/
noncomputable def swapProfile (σ : SSProfile) : SSProfile where
  w1A := σ.w1B
  w1B := σ.w1A
  resp1 := fun w1 =>
    let y := σ.resp1 (fun i => w1 i.other)
    ⟨fun i => y.s1 i.other, fun i => y.inv i.other⟩
  price2 := fun I => ((σ.price2 (fun i => I i.other)).2, (σ.price2 (fun i => I i.other)).1)
  resp2 := fun I w2 i => σ.resp2 (fun j => I j.other) (fun j => w2 j.other) i.other

lemma swapProfile_IsSPE {a d h : ℝ} {σ : SSProfile} (hσ : σ.IsSPE a d h) :
    (swapProfile σ).IsSPE a d h := by
  have hoth : ∀ (f : Product → ℝ), (fun j => f j.other.other) = f := fun f =>
    funext fun j => by cases j <;> rfl
  have hres2 : ∀ (I w2 q : Product → ℝ),
      resellerProfit2 a d I w2 q =
        resellerProfit2 a d (fun j => I j.other) (fun j => w2 j.other) (fun j => q j.other) := fun I w2 q => by
    unfold resellerProfit2 marketPrice; simp only [Product.other]; ring
  have h2b : Stage2bOptimal a d (swapProfile σ).resp2 := by
    intro I hI w2 hw2
    have hopt := hσ.1 (fun j => I j.other) (fun j => hI j.other) (fun j => w2 j.other) (fun j => hw2 j.other)
    refine ⟨fun i => hopt.1 i.other, fun q hq => ?_⟩
    rw [hres2 I w2 q, hres2 I w2 ((swapProfile σ).resp2 I w2)]
    exact hopt.2 (fun j => q j.other) (fun j => hq j.other)
  have h2a : Stage2aNash (swapProfile σ).resp2 (swapProfile σ).price2 := by
    intro I hI
    have hn := hσ.2.1 (fun j => I j.other) (fun j => hI j.other)
    have hpair_swap : ∀ (x y : ℝ), (fun j : Product => pair x y j.other) = pair y x := fun x y =>
      funext fun j => by cases j <;> rfl
    constructor
    · intro yA
      have h := hn.2 yA
      unfold stage2Payoff at h ⊢
      dsimp only [swapProfile]
      rw [hpair_swap, hpair_swap]; exact h
    · intro yB
      have h := hn.1 yB
      unfold stage2Payoff at h ⊢
      dsimp only [swapProfile]
      rw [hpair_swap, hpair_swap]; exact h
  have hp2_swap : ∀ (I : Product → ℝ),
      (fun j => price2Fun (swapProfile σ).price2 I j.other) = price2Fun σ.price2 (fun j => I j.other) := fun I =>
    funext fun j => by cases j <;> rfl
  have h1b : ∀ w1, Nonneg w1 → Period1BestResponse a d h (swapProfile σ).resp2 (swapProfile σ).price2 w1 ((swapProfile σ).resp1 w1) := by
    intro w1 hw1
    have hopt := hσ.2.2.1 (fun j => w1 j.other) (fun j => hw1 j.other)
    have htot : ∀ y : Stock, ssResellerTotal a d h (swapProfile σ).resp2 (swapProfile σ).price2 w1 y =
        ssResellerTotal a d h σ.resp2 σ.price2 (fun j => w1 j.other)
          ⟨fun j => y.s1 j.other, fun j => y.inv j.other⟩ := fun y => by
      have hq : ∀ i : Product, (swapProfile σ).resp2 y.inv (price2Fun (swapProfile σ).price2 y.inv) i =
          σ.resp2 (fun j => y.inv j.other) (price2Fun σ.price2 (fun j => y.inv j.other)) i.other := fun i => by
        change σ.resp2 (fun j => y.inv j.other) (fun j => price2Fun (swapProfile σ).price2 y.inv j.other) i.other = _
        rw [hp2_swap]
      have hpA : price2Fun (swapProfile σ).price2 y.inv .A = price2Fun σ.price2 (fun j => y.inv j.other) .B := rfl
      have hpB : price2Fun (swapProfile σ).price2 y.inv .B = price2Fun σ.price2 (fun j => y.inv j.other) .A := rfl
      unfold ssResellerTotal resellerProfit resellerTerm marketPrice pricesAfter planAfter Plan.q1 Plan.s2
      dsimp only
      rw [show (Product.A.other : Product) = .B from rfl, show (Product.B.other : Product) = .A from rfl]
      rw [hq .A, hq .B, hpA, hpB]
      rw [show (Product.A.other : Product) = .B from rfl, show (Product.B.other : Product) = .A from rfl]
      ring
    refine ⟨fun i => hopt.1 i.other, fun z hz => ?_⟩
    rw [htot z, htot ((swapProfile σ).resp1 w1)]
    have hswap_r1 : (⟨fun j => ((swapProfile σ).resp1 w1).s1 j.other,
        fun j => ((swapProfile σ).resp1 w1).inv j.other⟩ : Stock) = σ.resp1 (fun j => w1 j.other) := by
      cases h : σ.resp1 (fun j => w1 j.other) with | mk s I =>
        simp only [swapProfile, h, hoth]
    rw [hswap_r1]
    exact hopt.2 ⟨fun j => z.s1 j.other, fun j => z.inv j.other⟩ (fun j => hz j.other)
  have hNash : CompetingChains.Cournot.IsPureNash ((swapProfile σ).payoff .A) ((swapProfile σ).payoff .B)
      (swapProfile σ).w1A (swapProfile σ).w1B := by
    have hpay : ∀ (i : Product) (x y : ℝ≥0), (swapProfile σ).payoff i x y = σ.payoff i.other y x := fun i x y => by
      have hp : (fun j : Product => pair (x : ℝ) (y : ℝ) j.other) = pair (y : ℝ) (x : ℝ) :=
        funext fun j => by cases j <;> rfl
      have hr1_s1 : ((swapProfile σ).resp1 (pair (x : ℝ) (y : ℝ))).s1 i =
          (σ.resp1 (pair (y : ℝ) (x : ℝ))).s1 i.other := by dsimp only [swapProfile]; rw [hp]
      have hr1_inv : ((swapProfile σ).resp1 (pair (x : ℝ) (y : ℝ))).inv =
          fun j => (σ.resp1 (pair (y : ℝ) (x : ℝ))).inv j.other := by dsimp only [swapProfile]; rw [hp]
      have hinv2 : (fun j => ((swapProfile σ).resp1 (pair (x : ℝ) (y : ℝ))).inv j.other) =
          (σ.resp1 (pair (y : ℝ) (x : ℝ))).inv := by rw [hr1_inv, hoth]
      have hp2_i : price2Fun (swapProfile σ).price2 ((swapProfile σ).resp1 (pair (x : ℝ) (y : ℝ))).inv i =
          price2Fun σ.price2 (σ.resp1 (pair (y : ℝ) (x : ℝ))).inv i.other := by
        have h := congr_fun (hp2_swap ((swapProfile σ).resp1 (pair (x : ℝ) (y : ℝ))).inv) i.other
        rw [hinv2] at h; cases i <;> exact h
      have hq2_i : (swapProfile σ).resp2 ((swapProfile σ).resp1 (pair (x : ℝ) (y : ℝ))).inv
            (price2Fun (swapProfile σ).price2 ((swapProfile σ).resp1 (pair (x : ℝ) (y : ℝ))).inv) i =
          σ.resp2 (σ.resp1 (pair (y : ℝ) (x : ℝ))).inv
            (price2Fun σ.price2 (σ.resp1 (pair (y : ℝ) (x : ℝ))).inv) i.other := by
        change σ.resp2 (fun j => ((swapProfile σ).resp1 (pair (x : ℝ) (y : ℝ))).inv j.other)
          (fun j => price2Fun (swapProfile σ).price2 ((swapProfile σ).resp1 (pair (x : ℝ) (y : ℝ))).inv j.other) i.other = _
        rw [hp2_swap, hinv2]
      have hinv_i : ((swapProfile σ).resp1 (pair (x : ℝ) (y : ℝ))).inv i =
          (σ.resp1 (pair (y : ℝ) (x : ℝ))).inv i.other := congr_fun hr1_inv i
      have hw1_i : pair (x : ℝ) (y : ℝ) i = pair (y : ℝ) (x : ℝ) i.other := by cases i <;> rfl
      unfold SSProfile.payoff supplierProfit pricesAfter planAfter Plan.q1; dsimp only
      rw [hw1_i, hr1_s1, hinv_i, hp2_i, hq2_i]
    exact ⟨fun yA => by rw [hpay .A, hpay .A]; exact hσ.2.2.2.2 yA,
           fun yB => by rw [hpay .B, hpay .B]; exact hσ.2.2.2.1 yB⟩
  exact ⟨h2b, h2a, h1b, hNash⟩

end LongShortSI.Prop1iiAux

theorem solution (a d h : ℝ) (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    (hSSI a d ≤ h → ∃ σ : SSProfile, σ.IsSPE a d h ∧
      (σ.w1A : ℝ) = a * (1 - d) / (2 - d) ∧ (σ.w1B : ℝ) = a * (1 - d) / (2 - d) ∧
      MatchesSSNI a d (σ.outcome a d h)) ∧
    (hSSI a d < h → ∀ σ : SSProfile, σ.IsSPE a d h →
      (σ.w1A : ℝ) = a * (1 - d) / (2 - d) ∧ (σ.w1B : ℝ) = a * (1 - d) / (2 - d) ∧
      MatchesSSNI a d (σ.outcome a d h)) := by
  open LongShortSI.Prop1iiAux in
  have hthr := ssi_threshold a d ha hd0 hd1
  have hni_le : hSSNI a d ≤ hSSI a d := hthr.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun hh => exists_SSNI_SPE ha hd0 hd1 (le_trans hni_le hh), fun hh σ hσ => ?_⟩
  have hh_ni : hSSNI a d < h := lt_of_le_of_lt hni_le hh
  have hwLL_eq : wLL a d = a * (1 - d) / (2 - d) := by unfold wLL; ring
  have h8d2 : 0 < 8 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  by_cases hs : invSingle a d h (σ.w1A : ℝ) ≤ 0 ∧ invSingle a d h (σ.w1B : ℝ) ≤ 0
  · rcases unique_zero_inv_SPE ha hd0 hd1 hh_ni hσ hs.1 hs.2 with ⟨h1, h2⟩
    exact ⟨by rw [h1, hwLL_eq], by rw [h2, hwLL_eq], matchesSSNI_of_prices ha hd0 hd1 hh_ni.le hσ h1 h2⟩
  · exfalso
    by_cases hint : 0 < invFOC a d h (σ.w1A : ℝ) (σ.w1B : ℝ) ∧ 0 < invFOC a d h (σ.w1B : ℝ) (σ.w1A : ℝ)
    · exact no_interior_inv_SPE ha hd0 hd1 hh hσ hint.1 hint.2
    · by_cases hA : 0 < invSingle a d h (σ.w1A : ℝ) ∧ invFOC a d h (σ.w1B : ℝ) (σ.w1A : ℝ) ≤ 0
      · exact no_singleA_SPE ha hd0 hd1 hh_ni hσ hA.1 hA.2
      · by_cases hB : 0 < invSingle a d h (σ.w1B : ℝ) ∧ invFOC a d h (σ.w1A : ℝ) (σ.w1B : ℝ) ≤ 0
        · exact no_singleA_SPE ha hd0 hd1 hh_ni (swapProfile_IsSPE hσ) hB.1 hB.2
        · have hrelA := invFOC_add_mul_eq_invSingle a d h (σ.w1A : ℝ) (σ.w1B : ℝ) hd0 hd1
          have hrelB := invFOC_add_mul_eq_invSingle a d h (σ.w1B : ℝ) (σ.w1A : ℝ) hd0 hd1
          set ρ := d * (8 - d ^ 2) / (12 - d ^ 2)
          have hρ0 : 0 ≤ ρ := by simp only [ρ]; positivity
          have hρ1 : ρ < 1 := by
            simp only [ρ]; rw [div_lt_one h12d2]
            have : 12 - d ^ 2 - d * (8 - d ^ 2) = (2 - d) ^ 2 * (3 + d) := by ring
            have : 0 < (2 - d) ^ 2 * (3 + d) := by
              have : 0 < 2 - d := by linarith
              have : 0 < 3 + d := by linarith
              positivity
            linarith
          have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
          by_cases hsA : 0 < invSingle a d h (σ.w1A : ℝ)
          · have hFB : 0 < invFOC a d h (σ.w1B : ℝ) (σ.w1A : ℝ) := by
              by_contra h'; push Not at h'; exact hA ⟨hsA, h'⟩
            have hFA : invFOC a d h (σ.w1A : ℝ) (σ.w1B : ℝ) ≤ 0 := by
              by_contra h'; push Not at h'; exact hint ⟨h', hFB⟩
            have hsB : invSingle a d h (σ.w1B : ℝ) ≤ 0 := by
              by_contra h'; push Not at h'; exact hB ⟨h', hFA⟩
            have hcomb : invSingle a d h (σ.w1A : ℝ) - ρ * invSingle a d h (σ.w1B : ℝ) =
                (1 - ρ ^ 2) * invFOC a d h (σ.w1A : ℝ) (σ.w1B : ℝ) := by
              simp only [ρ]; linear_combination -hrelA + (d * (8 - d ^ 2) / (12 - d ^ 2)) * hrelB
            nlinarith
          · push Not at hsA
            have hsB : 0 < invSingle a d h (σ.w1B : ℝ) := by
              by_contra h'; push Not at h'; exact hs ⟨hsA, h'⟩
            have hFA : 0 < invFOC a d h (σ.w1A : ℝ) (σ.w1B : ℝ) := by
              by_contra h'; push Not at h'; exact hB ⟨hsB, h'⟩
            have hFB : invFOC a d h (σ.w1B : ℝ) (σ.w1A : ℝ) ≤ 0 := by
              by_contra h'; push Not at h'; exact hint ⟨hFA, h'⟩
            have hcomb : invSingle a d h (σ.w1B : ℝ) - ρ * invSingle a d h (σ.w1A : ℝ) =
                (1 - ρ ^ 2) * invFOC a d h (σ.w1B : ℝ) (σ.w1A : ℝ) := by
              simp only [ρ]; linear_combination -hrelB + (d * (8 - d ^ 2) / (12 - d ^ 2)) * hrelA
            nlinarith
