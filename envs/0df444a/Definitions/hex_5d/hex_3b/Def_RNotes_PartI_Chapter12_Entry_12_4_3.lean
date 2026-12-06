-- Prove2me | Definitions.hex_5d.hex_3b.Def_RNotes_PartI_Chapter12_Entry_12_4_3
-- name    : RNotes_PartI_Chapter12_Entry_12_4_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:03:10.487755+00:00
-- url     : https://prove2.me/theorems/5d3b88bc-689b-5e3f-a58f-e51ba0348f50
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_4_3
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_4_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 117 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_4_3 of the rnote repository at 10f18208.

import Definitions.hex_2e.hex_67.Def_RNotes_PartI_Chapter12_Statements
import Definitions.hex_7b.hex_03.Def_RNotes_PartI_Chapter12_Entry_12_2_1
import Definitions.hex_ed.hex_1b.Def_RNotes_PartI_Chapter12_Entry_12_3_9
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_be.hex_91.Def_RNotes_PartII_Chapter06_Entry_6_3_7_PochhammerAnalytic
import Definitions.hex_f5.hex_43.Def_RNotes_PartII_Chapter06_Entry_6_3_7_PochhammerBounds
import Definitions.hex_a4.hex_87.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_ThetaAllPoles
import Definitions.hex_35.hex_1f.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_QPeriodic
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 12.4.3

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 12.4.3.
The statement is the proposition `RNotes.PartI.Chapter12.entry_12_4_3` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter12.Entry_12_4_3

open RNotes RNotes.PartI.Chapter12
open Filter
open scoped Topology BigOperators
open RNotes.PartII.Chapter06.ClearedSeed637
open RNotes.PartIII.Chapter02.Entry_2_1_2.GDup

noncomputable section

private abbrev Q (q : ℂ) : ℂ := q ^ 2
private abbrev poch (a b : ℂ) (n : ℕ) : ℂ := Upstream.finiteQPoch a b n

private theorem squareDisk (q : ℂ) (hq : ‖q‖ < 1) : ‖Q q‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

private theorem square_ge (n : ℕ) : n ≤ n ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Nat.mul_le_mul_left (n + 1) (show 1 ≤ n + 1 by omega)
    simpa [pow_two] using h

private theorem product_head (x b : ℂ) (hb : ‖b‖ < 1) :
    pinf x b = (1 - x) * pinf (x * b) b := by
  have h := qPochhammerInfinity_eq_finite_mul_shift x b hb 1
  simpa [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_zero] using h

private theorem product_one_zero (b : ℂ) (hb : ‖b‖ < 1) :
    pinf 1 b = 0 := by
  rw [product_head 1 b hb]
  simp

private def W (q : ℂ) (j : ℤ) : ℂ := q ^ (2 * j ^ 2 + j)
private def fTerm (q a : ℂ) (j : ℤ) : ℂ := W q j / (1 + a * (Q q) ^ j)
private def F (q a : ℂ) : ℂ := ∑' j : ℤ, fTerm q a j
private def C (q : ℂ) : ℂ := pinf q (Q q) / pinf (Q q) (Q q)

private def Regular (q a : ℂ) : Prop :=
  ∀ j : ℤ, a ≠ -((Q q) ^ j)

private theorem base_zpow (q : ℂ) (j : ℤ) : (Q q) ^ j = q ^ (2 * j) := by
  rw [zpow_mul] <;> rfl

private theorem twice_forward (j : ℤ) :
    2 * thetaForwardInteger j = j * (j + 1) := by
  unfold thetaForwardInteger
  rw [mul_comm]
  exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one j)

private theorem twice_backward (j : ℤ) :
    2 * thetaBackwardInteger j = j * (j - 1) := by
  unfold thetaBackwardInteger
  rw [mul_comm]
  have hdiv : (2 : ℤ) ∣ j * (j - 1) := by
    convert Int.two_dvd_mul_add_one (j - 1) using 1
    ring
  exact Int.ediv_mul_cancel hdiv

private theorem W_theta (q : ℂ) (hq0 : q ≠ 0) (j : ℤ) :
    W q j = ramanujanThetaTerm (q ^ 3) q j := by
  have he : 2 * j ^ 2 + j =
      3 * thetaForwardInteger j + thetaBackwardInteger j := by
    nlinarith [twice_forward j, twice_backward j]
  unfold W ramanujanThetaTerm
  rw [he, zpow_add₀ hq0, zpow_mul,
    ← thetaForwardExponent_cast, ← thetaBackwardExponent_cast]
  <;> simp only [zpow_natCast, zpow_ofNat] <;> rfl

private theorem W_summable (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable (W q) := by
  have h : ‖q ^ 3 * q‖ < 1 := by
    rw [← pow_succ, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact (thetaSummable_of_norm_mul_lt_one (q ^ 3) q h).congr
    (fun j => (W_theta q hq0 j).symm)

private theorem C_W (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    C q * (∑' j : ℤ, W q j) = 1 := by
  have hQ := squareDisk q hq
  have h4 : ‖q ^ 3 * q‖ < 1 := by
    rw [← pow_succ, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have htheta : (∑' j : ℤ, W q j) =
      pinf (-(q ^ 3)) ((Q q) ^ 2) * pinf (-q) ((Q q) ^ 2) *
        pinf ((Q q) ^ 2) ((Q q) ^ 2) := by
    calc
      (∑' j : ℤ, W q j) = ramanujanTheta (q ^ 3) q :=
        tsum_congr (W_theta q hq0)
      _ = _ := by
        rw [ramanujanTheta_eq_thetaProduct _ _ (pow_ne_zero 3 hq0) hq0 h4,
          ramanujanThetaProduct, show q ^ 3 * q = (Q q) ^ 2 by unfold Q; ring]
  have hm : pinf (-q) (Q q) =
      pinf (-q) ((Q q) ^ 2) * pinf ((-q) * Q q) ((Q q) ^ 2) :=
    qPochhammerInfinity_even_odd (-q) (Q q) hQ
  rw [show (-q) * Q q = -(q ^ 3) by unfold Q; ring] at hm
  have he : pinf (Q q) (Q q) =
      pinf (Q q) ((Q q) ^ 2) * pinf (Q q * Q q) ((Q q) ^ 2) :=
    qPochhammerInfinity_even_odd (Q q) (Q q) hQ
  rw [show Q q * Q q = (Q q) ^ 2 by ring] at he
  have hneg : pinf q (Q q) * pinf (-q) (Q q) =
      pinf (Q q) ((Q q) ^ 2) :=
    qPochhammerInfinity_mul_neg q (Q q) hQ
  have hprod : pinf q (Q q) * (∑' j : ℤ, W q j) = pinf (Q q) (Q q) := by
    rw [htheta]
    calc
      _ = pinf q (Q q) * pinf (-q) (Q q) *
          pinf ((Q q) ^ 2) ((Q q) ^ 2) := by rw [hm]; ring
      _ = _ := by rw [hneg, ← he]
  have hne := eulerPochhammerInfinity_ne_zero (Q q) hQ
  unfold C
  rw [div_mul_eq_mul_div₀, hprod, div_self hne]

private theorem f_pos (q a : ℂ) (n : ℕ) :
    fTerm q a (n : ℤ) =
      q ^ (2 * n ^ 2 + n) * (1 + a * (Q q) ^ n)⁻¹ := by
  unfold fTerm W
  rw [show 2 * (n : ℤ) ^ 2 + n = ((2 * n ^ 2 + n : ℕ) : ℤ) by norm_num,
    zpow_natCast, zpow_natCast, div_eq_mul_inv]

private theorem f_neg (q a : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    fTerm q a (-(n : ℤ)) =
      q ^ (2 * n ^ 2 + n) * ((Q q) ^ n + a)⁻¹ := by
  have hx : (Q q) ^ n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hq0)
  unfold fTerm W
  rw [zpow_neg, zpow_natCast,
    show 1 + a * ((Q q) ^ n)⁻¹ = ((Q q) ^ n + a) / (Q q) ^ n by
      field_simp [hx] <;> ring,
    div_div_eq_mul_div]
  have hnum : q ^ (2 * (-(n : ℤ)) ^ 2 + -(n : ℤ)) * (Q q) ^ n =
      q ^ (2 * n ^ 2 + n) := by
    rw [← zpow_natCast (Q q) n, base_zpow, ← zpow_add₀ hq0,
      ← zpow_natCast q (2 * n ^ 2 + n)]
    congr 1
    push_cast
    ring
  rw [hnum, div_eq_mul_inv]

private theorem F_summable (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) : Summable (fTerm q a) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (squareDisk q hq)
  have hd1 : Tendsto (fun n : ℕ => 1 + a * (Q q) ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hp.const_mul a)
  have hd2 : Tendsto (fun n : ℕ => (Q q) ^ n + a) atTop (𝓝 a) := by
    simpa using hp.add tendsto_const_nhds
  have hk : ∀ n : ℕ, n ≤ 2 * n ^ 2 + n := by
    intro n
    omega
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact (PF.summable_pow_mul_of_tendsto hq
      (k := fun n => 2 * n ^ 2 + n) hk
      (hd1.inv₀ one_ne_zero)).congr (fun n => (f_pos q a n).symm)
  · exact (PF.summable_pow_mul_of_tendsto hq
      (k := fun n => 2 * n ^ 2 + n) hk
      (hd2.inv₀ ha)).congr (fun n => (f_neg q a hq0 n).symm)

private theorem regular_den (q a : ℂ) (hq0 : q ≠ 0)
    (hr : Regular q a) (j : ℤ) : 1 + a * (Q q) ^ j ≠ 0 := by
  intro hz
  apply hr (-j)
  rw [zpow_neg]
  have hx := zpow_ne_zero j (pow_ne_zero 2 hq0)
  apply mul_right_cancel₀ hx
  rw [neg_mul, inv_mul_cancel₀ hx]
  linear_combination hz

private theorem F_pointwise (q a : ℂ) (hq0 : q ≠ 0)
    (hr : Regular q a) (j : ℤ) :
    fTerm q (a * Q q) (j - 1) =
      a ^ 2 * q * fTerm q a j + W q (j - 1) - a * q * W q (-j) := by
  have hQ0 : Q q ≠ 0 := pow_ne_zero _ hq0
  have hx : (Q q) ^ j ≠ 0 := zpow_ne_zero _ hQ0
  have hd := regular_den q a hq0 hr j
  have hxprev : (Q q) ^ (j - 1) = (Q q) ^ j / Q q := by
    rw [zpow_sub₀ hQ0, zpow_one]
  have hden : 1 + (a * Q q) * (Q q) ^ (j - 1) =
      1 + a * (Q q) ^ j := by
    rw [hxprev]
    field_simp [hQ0] <;> ring
  have h1 : W q (j - 1) * ((Q q) ^ j) ^ 2 = q * W q j := by
    unfold W
    rw [base_zpow, ← zpow_natCast (q ^ (2 * j)) 2, ← zpow_mul,
      ← zpow_add₀ hq0]
    have he : 2 * (j - 1) ^ 2 + (j - 1) + 2 * j * ((2 : ℕ) : ℤ) =
        1 + (2 * j ^ 2 + j) := by
      norm_num <;> ring
    rw [he, zpow_add₀ hq0, zpow_one]
  have h2 : W q (-j) * (Q q) ^ j = W q j := by
    unfold W
    rw [base_zpow, ← zpow_add₀ hq0]
    congr 1
    ring
  have h1' := (eq_div_iff (pow_ne_zero 2 hx)).2 h1
  have h2' := (eq_div_iff hx).2 h2
  unfold fTerm
  rw [hden, h1', h2']
  have halg (x d w : ℂ) (hx' : x ≠ 0) (hd' : d ≠ 0)
      (hde : d = 1 + a * x) :
      (q * w / x ^ 2) / d =
        a ^ 2 * q * (w / d) + q * w / x ^ 2 - a * q * (w / x) := by
    field_simp [hx', hd'] <;> simp only [hde] <;> ring
  exact halg _ _ _ hx hd rfl

private theorem F_shift (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hr : Regular q a) :
    F q (a * Q q) = a ^ 2 * q * F q a +
      (1 - a * q) * (∑' j : ℤ, W q j) := by
  let es : ℤ ≃ ℤ := Equiv.addRight (-1)
  let en : ℤ ≃ ℤ := ⟨fun j => -j, fun j => -j,
    fun j => neg_neg j, fun j => neg_neg j⟩
  have he1 : (∑' j : ℤ, W q (j - 1)) = ∑' j : ℤ, W q j := by
    change (∑' j : ℤ, W q (es j)) = _
    exact es.tsum_eq _
  have he2 : (∑' j : ℤ, W q (-j)) = ∑' j : ℤ, W q j := en.tsum_eq _
  have hs := F_summable q a hq hq0 ha
  have hw := W_summable q hq hq0
  have hw1 : Summable (fun j : ℤ => W q (j - 1)) := by
    change Summable (fun j : ℤ => W q (es j))
    exact hw.comp_injective es.injective
  have hw2 : Summable (fun j : ℤ => W q (-j)) := hw.comp_injective en.injective
  have hf : (∑' j : ℤ, fTerm q (a * Q q) (j - 1)) = F q (a * Q q) := by
    change (∑' j : ℤ, fTerm q (a * Q q) (es j)) = _
    exact es.tsum_eq _
  rw [← hf]
  calc
    (∑' j : ℤ, fTerm q (a * Q q) (j - 1)) =
      ∑' j : ℤ, (a ^ 2 * q * fTerm q a j + W q (j - 1) - a * q * W q (-j)) :=
        tsum_congr (F_pointwise q a hq0 hr)
    _ = _ := by
      rw [((hs.mul_left (a ^ 2 * q)).add hw1).tsum_sub (hw2.mul_left (a * q)),
        (hs.mul_left (a ^ 2 * q)).tsum_add hw1,
        tsum_mul_left, tsum_mul_left, he1, he2]
      unfold F
      ring

private theorem regular_mul (q a : ℂ) (hq0 : q ≠ 0) (hr : Regular q a) :
    Regular q (a * Q q) := by
  intro j h
  apply hr (j - 1)
  apply mul_right_cancel₀ (pow_ne_zero 2 hq0)
  rw [zpow_sub₀ (pow_ne_zero 2 hq0), zpow_one]
  field_simp [hq0]
  simpa [Q, mul_assoc] using h

private theorem regular_annulus (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hl : ‖Q q‖ < ‖a‖) (hu : ‖a‖ < 1) : Regular q a := by
  have hQ := squareDisk q hq
  have hρ : 0 < ‖Q q‖ := norm_pos_iff.mpr (pow_ne_zero 2 hq0)
  intro j hj
  have he : ‖a‖ = ‖Q q‖ ^ j := by rw [hj, norm_neg, norm_zpow]
  cases j with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast] at he
    cases n with
    | zero => simp at he; linarith
    | succ n =>
      have hle : ‖Q q‖ ^ (n + 1) ≤ ‖Q q‖ := by
        simpa using (pow_le_pow_of_le_one (norm_nonneg (Q q)) hQ.le
          (show 1 ≤ n + 1 by omega))
      linarith
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast] at he
    have hp : 0 < ‖Q q‖ ^ (n + 1) := pow_pos hρ _
    have hle : ‖Q q‖ ^ (n + 1) ≤ 1 :=
      pow_le_one₀ hρ.le hQ.le
    have hi : 1 ≤ (‖Q q‖ ^ (n + 1))⁻¹ :=
      one_le_inv_iff₀.mpr ⟨hp, hle⟩
    linarith

private abbrev R (q : ℂ) : ℂ := Q (Q q)
private abbrev P := thetaPair212
private def Phi (q : ℂ) : ℂ := PF.ramPhi (-q)

private lemma R_eq (q : ℂ) : R q = q^4 := by unfold R Q; ring

private lemma P_eq (b z : ℂ) :
    P b z = pinf z b * pinf (b/z) b := rfl

private lemma P_shift (b z : ℂ) (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (hz : z ≠ 0) :
    P b (b*z) = -(P b z)/z :=
  thetaPair_shift212 b z hb hb0 hz

private lemma P_inv (b z : ℂ) (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (hz : z ≠ 0) :
    P b z⁻¹ = -(P b z)/z :=
  thetaPair_inv212 b z hb hb0 hz

private lemma P_reflect (b z : ℂ) (hb0 : b ≠ 0) (hz : z ≠ 0) :
    P b (b/z) = P b z :=
  thetaPair_reflect212 b z hb0 hz

private lemma P_shift2 (b z : ℂ) (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (hz : z ≠ 0) :
    P b (b^2*z) = P b z/(b*z^2) := by
  rw [show b^2*z=b*(b*z) by ring,
    P_shift b (b*z) hb hb0 (mul_ne_zero hb0 hz),
    P_shift b z hb hb0 hz]
  field_simp [hb0,hz] <;> ring

private lemma P_orbit_zero (b : ℂ) (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (j : ℤ) :
    P b (b^j)=0 := by
  have h := orbit_predicate_transport212 b 1 hb0 one_ne_zero
    (fun x => P b x=0) (by
      intro x hx
      change (P b (b*x)=0) ↔ P b x=0
      rw [P_shift b x hb hb0 hx]
      simp [hx]) j
  simpa only [mul_one] using h.mpr (thetaPair_one212 b hb)

private lemma Phi_product (q : ℂ) (hq : ‖q‖ < 1) :
    Phi q = pinf q q / pinf (-q) q := by
  have hphi : PF.ramPhi (-q) = RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg q := by
    unfold PF.ramPhi RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg ramanujanTheta
    apply tsum_congr
    intro k
    unfold ramanujanThetaTerm
    rw [← pow_add]
    congr 1
    apply Int.ofNat_inj.mp
    push_cast
    rw [thetaForwardExponent_cast,thetaBackwardExponent_cast,sq_abs]
    have h1 : 2 * thetaForwardInteger k = k * (k + 1) :=
      Int.mul_ediv_cancel' (Int.even_mul_succ_self k).two_dvd
    have h2 : 2 * thetaBackwardInteger k = k * (k - 1) :=
      Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd
    nlinarith
  change PF.ramPhi (-q)=_
  rw [hphi,RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg_eq_product_quotient q hq]

private lemma Phi_ne (q : ℂ) (hq : ‖q‖ < 1) : Phi q ≠ 0 := by
  rw [Phi_product q hq]
  exact div_ne_zero (eulerPochhammerInfinity_ne_zero q hq)
    (qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq)

private def X (q : ℂ) (j : ℤ) : ℂ := q*(Q q)^j
private def vWeight (q : ℂ) (j : ℤ) : ℂ := (-1:ℂ)^j*q^(j^2)
private def hTerm (q a : ℂ) (j : ℤ) : ℂ := vWeight q j*X q j/(1-a*X q j)
private def H (q a : ℂ) : ℂ := ∑' j : ℤ,hTerm q a j
private def HR (q a : ℂ) : Prop := ∀ j : ℤ, a ≠ X q j

private lemma X_pow (q : ℂ) (hq0 : q ≠ 0) (j : ℤ) :
    X q j=q^(2*j+1) := by
  unfold X
  rw [base_zpow,← zpow_one_add₀ hq0]
  congr 1 <;> ring

private lemma X_ne (q : ℂ) (hq0 : q ≠ 0) (j : ℤ) : X q j ≠ 0 :=
  mul_ne_zero hq0 (zpow_ne_zero j (pow_ne_zero 2 hq0))

private lemma X_reflect (q : ℂ) (hq0 : q ≠ 0) (j : ℤ) :
    X q (-j-1)=(X q j)⁻¹ := by
  rw [X_pow q hq0,X_pow q hq0,← zpow_neg]
  congr 1 <;> ring

private lemma X_prev (q : ℂ) (hq0 : q ≠ 0) (j : ℤ) :
    Q q*X q (j-1)=X q j := by
  rw [X_pow q hq0,X_pow q hq0]
  unfold Q
  rw [← zpow_natCast q 2,← zpow_add₀ hq0]
  congr 1 <;> push_cast <;> ring

private lemma HR_mul (q a : ℂ) (hq0 : q ≠ 0) (hr : HR q a) : HR q (a*Q q) := by
  intro j hj
  apply hr (j-1)
  apply mul_left_cancel₀ (pow_ne_zero 2 hq0)
  rw [X_prev q hq0]
  simpa only [mul_comm] using hj

private lemma HR_inv (q a : ℂ) (hq0 : q ≠ 0) (hr : HR q a) : HR q a⁻¹ := by
  intro j hj
  apply hr (-j-1)
  rw [X_reflect q hq0,← hj,inv_inv]

private lemma regular_inv (b a : ℂ) (hr : Regular b a) : Regular b a⁻¹ := by
  intro j hj
  apply hr (-j)
  have h := congrArg Inv.inv hj
  simpa only [inv_inv,inv_neg,zpow_neg] using h

private lemma Hden (q a : ℂ) (hq0 : q ≠ 0) (hr : HR q a) (j : ℤ) :
    1-a*X q j ≠ 0 := by
  intro h
  apply hr (-j-1)
  rw [X_reflect q hq0]
  apply mul_right_cancel₀ (X_ne q hq0 j)
  rw [inv_mul_cancel₀ (X_ne q hq0 j)]
  linear_combination -h

private lemma v_step (q : ℂ) (hq0 : q ≠ 0) (j : ℤ) :
    vWeight q (j+1) = -vWeight q j*X q j := by
  rw [X_pow q hq0]
  unfold vWeight
  rw [zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0) j 1,zpow_one,
    show (j+1)^2=j^2+(2*j+1) by ring,zpow_add₀ hq0]
  ring

private lemma v_neg (q : ℂ) (j : ℤ) : vWeight q (-j)=vWeight q j := by
  unfold vWeight
  rw [neg_sq,zpow_neg,← inv_zpow]
  norm_num

private lemma v_eq (q : ℂ) (j : ℤ) : vWeight q j=(-q)^(j^2) := by
  obtain ⟨k,hk⟩ := (Int.even_mul_pred_self j).two_dvd
  have hsign : (-1:ℂ)^(j^2)=(-1:ℂ)^j := by
    rw [show j^2=j+2*k by nlinarith [hk],
      zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),zpow_mul]
    norm_num
  rw [show -q=(-1:ℂ)*q by ring,mul_zpow,hsign]
  rfl

private lemma v_summable (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable (vWeight q) := by
  have h : ‖(-q)*(-q)‖ < 1 := by
    rw [show (-q)*(-q)=q^2 by ring]
    exact squareDisk q hq
  apply (thetaSummable_of_norm_mul_lt_one (-q) (-q) h).congr
  intro j
  rw [thetaTerm_eq_jacobiTerm_of_sq (-q) (-q) (-q)
    (neg_ne_zero.mpr hq0) (neg_ne_zero.mpr hq0) (by ring) j,
    div_self (neg_ne_zero.mpr hq0),one_zpow,one_mul,v_eq]

private lemma v_sum (q : ℂ) : (∑' j : ℤ,vWeight q j)=Phi q := by
  unfold Phi PF.ramPhi
  apply tsum_congr
  intro j
  rw [v_eq]
  have he : ((j.natAbs^2:ℕ):ℤ)=j^2 := by push_cast <;> simp [sq_abs]
  rw [← he,zpow_natCast]

private def hw (q : ℂ) (n : ℕ) : ℂ := (-1:ℂ)^n*q^((n+1)^2)

private lemma vX_nat (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    vWeight q (n:ℤ)*X q (n:ℤ)=hw q n := by
  rw [X_pow q hq0]
  unfold vWeight hw
  rw [zpow_natCast,mul_assoc,← zpow_add₀ hq0]
  have he : (n:ℤ)^2+(2*(n:ℤ)+1)=(((n+1)^2:ℕ):ℤ) := by push_cast <;> ring
  rw [he,zpow_natCast]

private lemma h_pos (q a : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    hTerm q a (n:ℤ)=hw q n/(1-a*(q*(Q q)^n)) := by
  unfold hTerm
  rw [vX_nat q hq0]
  simp only [X,zpow_natCast]

private lemma h_neg_int (q a : ℂ) (hq0 : q ≠ 0) (hr : HR q a) (j : ℤ) :
    hTerm q a (-j-1)=vWeight q j*X q j/(a-X q j) := by
  have hx := X_ne q hq0 j
  have hd : a-X q j ≠ 0 := sub_ne_zero.mpr (hr j)
  have hv : vWeight q (-j-1)= -vWeight q j*X q j := by
    rw [show -j-1=-(j+1) by ring,v_neg,v_step q hq0]
  unfold hTerm
  rw [hv,X_reflect q hq0]
  have he : 1-a*(X q j)⁻¹=(X q j-a)/X q j := by
    field_simp [hx] <;> ring
  rw [he]
  field_simp [hx,hd,sub_ne_zero.mpr (hr j).symm] <;> ring

private lemma h_neg (q a : ℂ) (hq0 : q ≠ 0) (hr : HR q a) (n : ℕ) :
    hTerm q a (-((n:ℤ)+1))=hw q n/(a-q*(Q q)^n) := by
  rw [show -((n:ℤ)+1)= -(n:ℤ)-1 by ring,h_neg_int q a hq0 hr,vX_nat q hq0]
  simp only [X,zpow_natCast]

private lemma hw_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (hw q) := by
  apply (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded
  intro n
  simp only [hw,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
    (le_trans (by omega : n ≤ n+1) (square_ge (n+1)))

private lemma summable_split1243 (f : ℤ → ℂ) :
    Summable f ↔ (Summable (fun n : ℕ => f (n:ℤ))) ∧
      (Summable (fun n : ℕ => f (-((n:ℤ)+1)))) := by
  constructor
  · intro hs
    refine ⟨hs.comp_injective Nat.cast_injective, ?_⟩
    change Summable (fun n : ℕ => f (Int.negSucc n))
    exact hs.comp_injective (@Int.negSucc.inj)
  · rintro ⟨hp,hn⟩
    exact Summable.of_nat_of_neg_add_one hp hn

private lemma H_summable (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hr : HR q a) : Summable (hTerm q a) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (squareDisk q hq)
  have hx : Tendsto (fun n : ℕ => q*(Q q)^n) atTop (𝓝 0) := by simpa using hp.const_mul q
  have hd1 : Tendsto (fun n : ℕ => 1-a*(q*(Q q)^n)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hx.const_mul a)
  have hd2 : Tendsto (fun n : ℕ => a-q*(Q q)^n) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub hx
  obtain ⟨K1,hK1⟩ := (Metric.isBounded_range_of_tendsto _ (hd1.inv₀ one_ne_zero)).exists_norm_le
  obtain ⟨K2,hK2⟩ := (Metric.isBounded_range_of_tendsto _ (hd2.inv₀ ha)).exists_norm_le
  rw [summable_split1243]
  constructor
  · apply ((hw_summable q hq).norm.mul_right K1).of_norm_bounded
    intro n
    rw [h_pos q a hq0,div_eq_mul_inv,norm_mul]
    exact mul_le_mul_of_nonneg_left (hK1 _ ⟨n,rfl⟩) (norm_nonneg _)
  · apply ((hw_summable q hq).norm.mul_right K2).of_norm_bounded
    intro n
    rw [h_neg q a hq0 hr,div_eq_mul_inv,norm_mul]
    exact mul_le_mul_of_nonneg_left (hK2 _ ⟨n,rfl⟩) (norm_nonneg _)

private lemma H_shift (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hr : HR q a) :
    H q (a*Q q) = -a*H q a-Phi q := by
  let e : ℤ ≃ ℤ := Equiv.addRight (-1)
  have ht (j : ℤ) : hTerm q (a*Q q) (j-1) =
      -a*hTerm q a j-vWeight q j := by
    have hv := v_step q hq0 (j-1)
    rw [show j-1+1=j by ring] at hv
    have hh : vWeight q (j-1)*X q (j-1) = -vWeight q j := by
      linear_combination hv
    have hd : 1-(a*Q q)*X q (j-1)=1-a*X q j := by
      rw [mul_assoc,X_prev q hq0]
    unfold hTerm
    rw [hh,hd]
    field_simp [Hden q a hq0 hr j] <;> ring
  have hf : (∑' j : ℤ,hTerm q (a*Q q) (j-1))=H q (a*Q q) :=
    e.tsum_eq _
  rw [← hf]
  calc
    _ = ∑' j : ℤ,(-a*hTerm q a j-vWeight q j) := tsum_congr ht
    _ = _ := by
      rw [((H_summable q a hq hq0 ha hr).mul_left (-a)).tsum_sub
        (v_summable q hq hq0),tsum_mul_left,v_sum]
      rfl

private lemma F_inv (b a : ℂ) (hb0 : b ≠ 0) (ha : a ≠ 0)
    (hr : Regular b a) : F b a⁻¹ = a*F b a := by
  have ht (j : ℤ) : fTerm b a⁻¹ (-j)=a*fTerm b a j := by
    have hx : (Q b)^j ≠ 0 := zpow_ne_zero _ (pow_ne_zero 2 hb0)
    have hd := regular_den b a hb0 hr j
    have hw : W b (-j)*(Q b)^j=W b j := by
      unfold W
      rw [base_zpow,← zpow_add₀ hb0]
      congr 1 <;> ring
    unfold fTerm
    rw [(eq_div_iff hx).2 hw,zpow_neg]
    have he : 1+a⁻¹*((Q b)^j)⁻¹=(1+a*(Q b)^j)/(a*(Q b)^j) := by
      field_simp [ha,hx] <;> ring
    rw [he]
    field_simp [ha,hx,hd] <;> ring
  unfold F
  calc
    _ = ∑' j : ℤ,fTerm b a⁻¹ (-j) := ((Equiv.neg ℤ).tsum_eq _).symm
    _ = ∑' j : ℤ,(a*fTerm b a j) := tsum_congr ht
    _ = _ := tsum_mul_left

private lemma H_inv (q a : ℂ) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hr : HR q a) : H q a⁻¹=a*H q a := by
  let e : ℤ ≃ ℤ := ⟨fun j => -j-1,fun j => -j-1,by intro j; ring,by intro j; ring⟩
  have ht (j : ℤ) : hTerm q a⁻¹ (-j-1)=a*hTerm q a j := by
    rw [h_neg_int q a⁻¹ hq0 (HR_inv q a hq0 hr)]
    unfold hTerm
    have hd := Hden q a hq0 hr j
    have he : a⁻¹-X q j=(1-a*X q j)/a := by field_simp [ha] <;> ring
    rw [he]
    field_simp [ha,hd] <;> ring
  unfold H
  calc
    _ = ∑' j : ℤ,hTerm q a⁻¹ (-j-1) := (e.tsum_eq _).symm
    _ = ∑' j : ℤ,(a*hTerm q a j) := tsum_congr ht
    _ = _ := tsum_mul_left

/-! Deleted-factor products provide holomorphic cleared partial fractions. -/
private def «omit» (b z : ℂ) (n : ℕ) : ℂ :=
  poch z b n*pinf (z*b^(n+1)) b

private lemma omit_factor (b z : ℂ) (hb : ‖b‖ < 1) (n : ℕ) :
    pinf z b=(1-z*b^n)*«omit» b z n := by
  have hh : pinf z b=poch z b (n+1)*pinf (z*b^(n+1)) b :=
    qPochhammerInfinity_eq_finite_mul_shift z b hb (n+1)
  have hstep : poch z b (n+1)=poch z b n*(1-z*b^n) :=
    Upstream.finiteQPoch_succ z b n
  rw [hh,hstep]
  unfold «omit»
  ring

private def O (b z : ℂ) (u : ℕ → ℂ) : ℂ := ∑' n : ℕ,u n*«omit» b z n

private lemma O_eq (b z : ℂ) (hb : ‖b‖ < 1) (u : ℕ → ℂ)
    (hd : ∀ n : ℕ,1-z*b^n ≠ 0) :
    O b z u=pinf z b*(∑' n : ℕ,u n/(1-z*b^n)) := by
  unfold O
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [omit_factor b z hb n]
  field_simp [hd n] <;> ring

private lemma poch_diff (b : ℂ) (n : ℕ) :
    Differentiable ℂ (fun z : ℂ => poch z b n) := by
  induction n with
  | zero =>
    simpa only [poch,Upstream.finiteQPoch_zero] using
      (differentiable_const (1:ℂ) : Differentiable ℂ (fun _ : ℂ => (1:ℂ)))
  | succ n ih =>
    have he : (fun z : ℂ => poch z b (n+1)) =
        fun z => poch z b n*(1-z*b^n) := by
      funext z
      exact Upstream.finiteQPoch_succ z b n
    rw [he]
    exact ih.mul (by fun_prop)

private lemma O_diff (b : ℂ) (hb : ‖b‖ < 1) (u : ℕ → ℂ) (hu : Summable u) :
    Differentiable ℂ (fun z => O b z u) := by
  intro x
  let M : ℝ := ‖x‖+1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨K,hK,hbd⟩ := finite_and_infinite_pochhammer_uniform_bound637 b hb M hM
  have hs : Summable (fun n : ℕ => ‖u n‖*K^2) := hu.norm.mul_right _
  have hterm (n : ℕ) : DifferentiableOn ℂ
      (fun z => u n*«omit» b z n) (Metric.ball x 1) := by
    intro z hz
    have h1 := (poch_diff b n) z
    have h2 := (poch_differentiable637 b hb (z*b^(n+1))).comp z
      (differentiableAt_id.mul_const (b^(n+1)))
    exact ((h1.mul h2).const_mul (u n)).differentiableWithinAt
  have hmajor (n : ℕ) (z : ℂ) (hz : z ∈ Metric.ball x 1) :
      ‖u n*«omit» b z n‖ ≤ ‖u n‖*K^2 := by
    have hdist : ‖z-x‖ < 1 := by simpa [Metric.mem_ball,dist_eq_norm] using hz
    have htri := norm_add_le (z-x) x
    rw [sub_add_cancel] at htri
    have hzM : ‖z‖ ≤ M := by dsimp [M]; linarith
    have hzM' : ‖z*b^(n+1)‖ ≤ M := by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg z)
        (pow_le_one₀ (norm_nonneg b) hb.le)).trans hzM
    simp only [«omit»,norm_mul,pow_two]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul ((hbd z hzM).1 n) (hbd _ hzM').2 (norm_nonneg _) hK)
      (norm_nonneg _)
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    hs hterm Metric.isOpen_ball hmajor
  exact hd.differentiableAt (Metric.ball_mem_nhds x (by norm_num))

private lemma O_one (b : ℂ) (u : ℕ → ℂ) : O b 1 u=u 0*pinf b b := by
  have hz (n : ℕ) : poch 1 b (n+1)=0 := by
    induction n with
    | zero => simp [poch,Upstream.finiteQPoch_succ,Upstream.finiteQPoch_zero]
    | succ n ih =>
      have hstep : poch 1 b (n+1+1)=poch 1 b (n+1)*(1-1*b^(n+1)) :=
        Upstream.finiteQPoch_succ 1 b (n+1)
      rw [hstep,ih,zero_mul]
  unfold O
  rw [tsum_eq_single (0:ℕ)]
  · simp [«omit»,poch,Upstream.finiteQPoch_zero]
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp only [«omit»,hz,zero_mul,mul_zero]

private def clearPair (b z t a : ℂ) (u v : ℕ → ℂ) : ℂ :=
  pinf t b*O b z u+(1/a)*pinf z b*O b t v

private lemma clearPair_eq (b z t a : ℂ) (hb : ‖b‖ < 1) (u v : ℕ → ℂ)
    (hz : ∀ n : ℕ,1-z*b^n ≠ 0) (ht : ∀ n : ℕ,1-t*b^n ≠ 0) :
    clearPair b z t a u v=(pinf z b*pinf t b)*
      ((∑' n : ℕ,u n/(1-z*b^n))+(1/a)*(∑' n : ℕ,v n/(1-t*b^n))) := by
  unfold clearPair
  rw [O_eq b z hb u hz,O_eq b t hb v ht]
  ring

private lemma clearPair_diff (b : ℂ) (hb : ‖b‖ < 1) (u v : ℕ → ℂ)
    (hu : Summable u) (hv : Summable v) (z t : ℂ → ℂ) (a : ℂ) (ha : a ≠ 0)
    (hz : DifferentiableAt ℂ z a) (ht : DifferentiableAt ℂ t a) :
    DifferentiableAt ℂ (fun w => clearPair b (z w) (t w) w u v) a := by
  have h1 := (poch_differentiable637 b hb (t a)).comp a ht
  have h2 := (O_diff b hb u hu (z a)).comp a hz
  have h3 := (poch_differentiable637 b hb (z a)).comp a hz
  have h4 := (O_diff b hb v hv (t a)).comp a ht
  have hi : DifferentiableAt ℂ (fun w : ℂ => 1/w) a :=
    (differentiableAt_const (1:ℂ)).div differentiableAt_id ha
  exact (h1.mul h2).add ((hi.mul h3).mul h4)

private def u (b : ℂ) (n : ℕ) : ℂ := b^(2*n^2+n)

private lemma u_summable (b : ℂ) (hb : ‖b‖ < 1) : Summable (u b) := by
  apply (summable_geometric_of_lt_one (norm_nonneg b) hb).of_norm_bounded
  intro n
  rw [u,norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg b) hb.le (by omega)

private def FC (q a : ℂ) : ℂ :=
  clearPair (R q) (-a) (-(R q/a)) a (u (Q q)) (fun n => u (Q q) (n+1))
private def HC (q a : ℂ) : ℂ :=
  clearPair (Q q) (a*q) (q/a) a (hw q) (hw q)

private lemma FC_diff (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    DifferentiableAt ℂ (FC q) a := by
  have hu := u_summable (Q q) (squareDisk q hq)
  have hv : Summable (fun n : ℕ => u (Q q) (n+1)) :=
    hu.comp_injective (by intro i j hij; change i+1=j+1 at hij; omega)
  exact clearPair_diff (R q) (squareDisk _ (squareDisk q hq)) _ _ hu hv
    (fun w => -w) (fun w => -(R q/w)) a ha differentiableAt_id.neg
    (((differentiableAt_const (R q)).div differentiableAt_id ha).neg)

private lemma HC_diff (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    DifferentiableAt ℂ (HC q) a :=
  clearPair_diff (Q q) (squareDisk q hq) _ _ (hw_summable q hq) (hw_summable q hq)
    (fun w => w*q) (fun w => q/w) a ha (differentiableAt_id.mul_const q)
    ((differentiableAt_const q).div differentiableAt_id ha)

private lemma normalize_frac (a x w : ℂ) (ha : a ≠ 0) :
    w/(a+x)=(1/a)*(w/(1+x/a)) := by
  have he : 1+x/a=(a+x)/a := by field_simp [ha] <;> ring
  rw [he]
  by_cases h : a+x=0
  · simp [h]
  · field_simp [ha,h] <;> ring

private lemma F_pair (b a : ℂ) (hb : ‖b‖ < 1) (hb0 : b ≠ 0) (ha : a ≠ 0) :
    F b a = (∑' n : ℕ,u b n/(1+a*(Q b)^n))+
      (1/a)*(∑' n : ℕ,u b (n+1)/(1+(Q b/a)*(Q b)^n)) := by
  have hs := F_summable b a hb hb0 ha
  obtain ⟨hp,hn⟩ := (summable_split1243 (fTerm b a)).mp hs
  have hpos : (∑' n : ℕ, fTerm b a (n:ℤ)) =
      (∑' n : ℕ, u b n/(1+a*(Q b)^n)) := by
    apply tsum_congr
    intro n
    simpa only [u,div_eq_mul_inv] using f_pos b a n
  have hneg : (∑' n : ℕ, fTerm b a (-((n:ℤ)+1))) =
      (1/a)*(∑' n : ℕ, u b (n+1)/(1+(Q b/a)*(Q b)^n)) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    have hcast : -((n:ℤ)+1)= -((n+1:ℕ):ℤ) := by
      push_cast <;> ring
    have hpow : (Q b)^(n+1)/a=(Q b/a)*(Q b)^n := by
      rw [pow_succ' (Q b) n]
      ring
    calc
      fTerm b a (-((n:ℤ)+1)) = u b (n+1)/ (a+(Q b)^(n+1)) := by
        rw [hcast]
        simpa only [u,div_eq_mul_inv,add_comm a ((Q b)^(n+1))] using
          f_neg b a hb0 (n+1)
      _ = (1/a)*(u b (n+1)/(1+(Q b)^(n+1)/a)) :=
        normalize_frac a ((Q b)^(n+1)) (u b (n+1)) ha
      _ = _ := by rw [hpow]
  unfold F
  calc
    _ = (∑' n : ℕ, fTerm b a (n:ℤ)) +
        (∑' n : ℕ, fTerm b a (-((n:ℤ)+1))) :=
      tsum_of_nat_of_neg_add_one hp hn
    _ = _ := congrArg₂ (fun x y : ℂ => x+y) hpos hneg

private lemma H_pair (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : a ≠ 0) (hr : HR q a) :
    H q a=(∑' n : ℕ,hw q n/(1-(a*q)*(Q q)^n))+
      (1/a)*(∑' n : ℕ,hw q n/(1-(q/a)*(Q q)^n)) := by
  obtain ⟨hp,hn⟩ := (summable_split1243 (hTerm q a)).mp
    (H_summable q a hq hq0 ha hr)
  unfold H
  rw [tsum_of_nat_of_neg_add_one hp hn,← tsum_mul_left]
  congr 1
  · apply tsum_congr
    intro n
    rw [h_pos q a hq0,← mul_assoc]
  · apply tsum_congr
    intro n
    rw [h_neg q a hq0 hr,sub_eq_add_neg,normalize_frac a _ _ ha]
    rw [show 1+(-(q*(Q q)^n))/a=1-(q/a)*(Q q)^n by ring]

private lemma FC_eq (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hr : Regular (Q q) a) : FC q a=P (R q) (-a)*F (Q q) a := by
  have hd1 (n : ℕ) : 1-(-a)*(R q)^n ≠ 0 := by
    simpa only [neg_mul,sub_neg_eq_add,zpow_natCast] using
      regular_den (Q q) a (pow_ne_zero 2 hq0) hr (n:ℤ)
  have hd2 (n : ℕ) : 1-(-(R q/a))*(R q)^n ≠ 0 := by
    intro hz
    apply hr ((n+1:ℕ):ℤ)
    rw [zpow_natCast,pow_succ']
    field_simp [ha] at hz
    linear_combination hz
  unfold FC
  rw [clearPair_eq _ _ _ _ (squareDisk _ (squareDisk q hq)) _ _ hd1 hd2,
    F_pair (Q q) a (squareDisk q hq) (pow_ne_zero 2 hq0) ha,P_eq,div_neg]
  simp only [neg_mul,sub_neg_eq_add]

private lemma HC_eq (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hr : HR q a) : HC q a=P (Q q) (a*q)*H q a := by
  have hd1 (n : ℕ) : 1-(a*q)*(Q q)^n ≠ 0 := by
    simpa only [X,zpow_natCast,mul_assoc] using Hden q a hq0 hr (n:ℤ)
  have hd2 (n : ℕ) : 1-(q/a)*(Q q)^n ≠ 0 := by
    intro hz
    apply hr (n:ℤ)
    unfold X
    rw [zpow_natCast]
    field_simp [ha] at hz
    linear_combination hz
  unfold HC
  rw [clearPair_eq _ _ _ _ (squareDisk q hq) _ _ hd1 hd2,H_pair q a hq hq0 ha hr,
    P_eq,show Q q/(a*q)=q/a by unfold Q; field_simp [ha,hq0] <;> ring]

private def A (q a : ℂ) : ℂ := C (Q q)*F (Q q) a+(1/Phi q)*H q a
private def G (q a : ℂ) : ℂ :=
  C (Q q)*FC q a*P (Q q) (a*q)+(1/Phi q)*HC q a*P (R q) (-a)
private def D (q a : ℂ) : ℂ := P (R q) (-(a*Q q))

private lemma G_eq (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hf : Regular (Q q) a) (hh : HR q a) :
    G q a=A q a*(P (R q) (-a)*P (Q q) (a*q)) := by
  unfold G A
  rw [FC_eq q a hq hq0 ha hf,HC_eq q a hq hq0 ha hh]
  ring

private lemma G_diff (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    DifferentiableOn ℂ (G q) {0}ᶜ := by
  intro a ha
  have ha0 : a ≠ 0 := ha
  have hP1 := (thetaPair_differentiableAt212 (Q q) (a*q) (squareDisk q hq)
    (mul_ne_zero ha0 hq0)).comp a (differentiableAt_id.mul_const q)
  have hP2 := (thetaPair_differentiableAt212 (R q) (-a)
    (squareDisk _ (squareDisk q hq)) (neg_ne_zero.mpr ha0)).comp a differentiableAt_id.neg
  exact ((((FC_diff q a hq ha0).const_mul (C (Q q))).mul hP1).add
    (((HC_diff q a hq ha0).const_mul (1/Phi q)).mul hP2)).differentiableWithinAt

private lemma D_diff (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    DifferentiableOn ℂ (D q) {0}ᶜ := by
  intro a ha
  have ha0 : a ≠ 0 := ha
  exact ((thetaPair_differentiableAt212 (R q) (-(a*Q q))
    (squareDisk _ (squareDisk q hq)) (neg_ne_zero.mpr (mul_ne_zero ha0
      (pow_ne_zero 2 hq0)))).comp a
    (differentiableAt_id.mul_const (Q q)).neg).differentiableWithinAt

private lemma A_shift (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hf : Regular (Q q) a) (hh : HR q a) :
    A q (a*R q)=a^2*Q q*A q a := by
  have hQ := squareDisk q hq
  have hQ0 : Q q ≠ 0 := pow_ne_zero 2 hq0
  have hF := F_shift (Q q) a hQ hQ0 ha hf
  have hC := C_W (Q q) hQ hQ0
  have hH1 := H_shift q a hq hq0 ha hh
  have hH2 := H_shift q (a*Q q) hq hq0 (mul_ne_zero ha hQ0) (HR_mul q a hq0 hh)
  have h1 : C (Q q)*F (Q q) (a*R q) =
      a^2*Q q*(C (Q q)*F (Q q) a)+(1-a*Q q) := by
    rw [hF]
    linear_combination (1-a*Q q)*hC
  have h2 : (1/Phi q)*H q (a*R q)=
      a^2*Q q*((1/Phi q)*H q a)+(a*Q q-1) := by
    rw [show a*R q=(a*Q q)*Q q by unfold R Q; ring,hH2,hH1]
    field_simp [Phi_ne q hq] <;> ring
  unfold A
  rw [h1,h2]
  ring

private lemma G_shift_reg (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hf : Regular (Q q) a) (hh : HR q a) :
    G q (R q*a)=G q a/(a*Q q) := by
  have hQ := squareDisk q hq
  have hR := squareDisk (Q q) hQ
  have hQ0 : Q q ≠ 0 := pow_ne_zero 2 hq0
  have hR0 : R q ≠ 0 := pow_ne_zero 2 hQ0
  have hf' := regular_mul (Q q) a hQ0 hf
  have hh' : HR q (a*R q) := by
    rw [show a*R q=(a*Q q)*Q q by unfold R Q; ring]
    exact HR_mul q _ hq0 (HR_mul q a hq0 hh)
  rw [mul_comm (R q) a,G_eq q (a*R q) hq hq0 (mul_ne_zero ha hR0) hf' hh',
    G_eq q a hq hq0 ha hf hh,A_shift q a hq hq0 ha hf hh,
    show -(a*R q)=R q*(-a) by ring,
    P_shift (R q) (-a) hR hR0 (neg_ne_zero.mpr ha),
    show a*R q*q=(Q q)^2*(a*q) by unfold R; ring,
    P_shift2 (Q q) (a*q) hQ hQ0 (mul_ne_zero ha hq0)]
  field_simp [ha,hq0,hQ0] <;> unfold Q <;> ring

private lemma G_inv_reg (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hf : Regular (Q q) a) (hh : HR q a) : G q a⁻¹=G q a := by
  have hQ := squareDisk q hq
  have hQ0 : Q q ≠ 0 := pow_ne_zero 2 hq0
  have hR0 : R q ≠ 0 := pow_ne_zero 2 hQ0
  rw [G_eq q a⁻¹ hq hq0 (inv_ne_zero ha) (regular_inv _ _ hf) (HR_inv q a hq0 hh),
    G_eq q a hq hq0 ha hf hh]
  have hA : A q a⁻¹=a*A q a := by
    unfold A
    rw [F_inv (Q q) a hQ0 ha hf,H_inv q a hq0 ha hh]
    ring
  rw [hA,← inv_neg,P_inv (R q) (-a) (squareDisk _ hQ) hR0
    (neg_ne_zero.mpr ha),
    show a⁻¹*q=Q q/(a*q) by unfold Q; field_simp [ha,hq0] <;> ring,
    P_reflect (Q q) (a*q) hQ0 (mul_ne_zero ha hq0)]
  field_simp [ha] <;> ring

private lemma HR_annulus (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hl : ‖q‖ < ‖a‖) (hu : ‖a‖ < 1) : HR q a := by
  have hQ := squareDisk q hq
  have hb (n : ℕ) : ‖X q (n:ℤ)‖ ≤ ‖q‖ := by
    rw [X,zpow_natCast,norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)
  intro j hj
  cases j with
  | ofNat n =>
    rw [hj] at hl
    exact not_lt_of_ge (hb n) hl
  | negSucc n =>
    have he : Int.negSucc n= -(n:ℤ)-1 := by omega
    rw [he,X_reflect q hq0] at hj
    have hp : 0 < ‖X q (n:ℤ)‖ := norm_pos_iff.mpr (X_ne q hq0 _)
    have hle : ‖X q (n:ℤ)‖ ≤ 1 := (hb n).trans hq.le
    have hi : 1 ≤ ‖X q (n:ℤ)‖⁻¹ := one_le_inv_iff₀.mpr ⟨hp,hle⟩
    have hn : ‖a‖=‖X q (n:ℤ)‖⁻¹ := by rw [hj,norm_inv]
    linarith

private lemma extend_annulus (q : ℂ) (hq : ‖q‖ < 1) (f g : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f {0}ᶜ) (hg : DifferentiableOn ℂ g {0}ᶜ)
    (he : ∀ a : ℂ, ‖q‖ < ‖a‖ → ‖a‖ < 1 → f a=g a) :
    ∀ a : ℂ, a ≠ 0 → f a=g a := by
  let S : Set ℂ := {0}ᶜ
  have hS : IsOpen S := isOpen_compl_singleton
  have hconn : IsPreconnected S :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (0:ℂ)).isPreconnected
  let t : ℝ := (‖q‖+1)/2
  have ht : 0<t := by dsimp [t]; linarith [norm_nonneg q]
  have hn : ‖(t:ℂ)‖=t := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have hl : ‖q‖ < ‖(t:ℂ)‖ := by rw [hn]; dsimp [t]; linarith
  have hu : ‖(t:ℂ)‖ < 1 := by rw [hn]; dsimp [t]; linarith
  have htS : (t:ℂ) ∈ S := norm_pos_iff.mp ((norm_nonneg q).trans_lt hl)
  have ho : IsOpen {z : ℂ | ‖q‖ < ‖z‖ ∧ ‖z‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hz : ∀ᶠ z in 𝓝 (t:ℂ), (f z-g z)=0 := by
    filter_upwards [ho.mem_nhds ⟨hl,hu⟩] with z hz
    exact sub_eq_zero.mpr (he z hz.1 hz.2)
  have hall := ((hf.sub hg).analyticOnNhd hS).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconn htS hz
  intro a ha
  exact sub_eq_zero.mp (hall ha)

private lemma F_annulus (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hl : ‖q‖ < ‖a‖) (hu : ‖a‖ < 1) : Regular (Q q) a := by
  have hle : ‖R q‖ ≤ ‖q‖ := by
    rw [R_eq,norm_pow]
    simpa using pow_le_pow_of_le_one (norm_nonneg q) hq.le (by decide : 1≤4)
  exact regular_annulus (Q q) a (squareDisk q hq) (pow_ne_zero 2 hq0) (hle.trans_lt hl) hu

private lemma G_shift (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∀ a : ℂ, a ≠ 0 → G q (R q*a)=G q a/(a*Q q) := by
  have hR0 : R q ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hq0)
  have hG := G_diff q hq hq0
  apply extend_annulus q hq
  · intro a ha
    exact ((hG.differentiableAt (isOpen_compl_singleton.mem_nhds
      (mul_ne_zero hR0 (show a ≠ 0 from ha)))).comp a
      (differentiableAt_id.const_mul (R q))).differentiableWithinAt
  · intro a ha
    exact ((hG.differentiableAt (isOpen_compl_singleton.mem_nhds ha)).div
      (differentiableAt_id.mul_const (Q q))
      (mul_ne_zero (show a ≠ 0 from ha) (pow_ne_zero 2 hq0))).differentiableWithinAt
  · intro a hl hu
    exact G_shift_reg q a hq hq0 (norm_pos_iff.mp ((norm_nonneg q).trans_lt hl))
      (F_annulus q a hq hq0 hl hu) (HR_annulus q a hq hq0 hl hu)

private lemma G_inv (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∀ a : ℂ, a ≠ 0 → G q a⁻¹=G q a := by
  have hG := G_diff q hq hq0
  refine extend_annulus q hq (fun a => G q a⁻¹) (G q) ?_ hG ?_
  · intro a ha
    have ha0 : a ≠ 0 := ha
    exact ((hG.differentiableAt (isOpen_compl_singleton.mem_nhds (inv_ne_zero ha0))).comp a
      (hasDerivAt_inv ha0).differentiableAt).differentiableWithinAt
  · intro a hl hu
    exact G_inv_reg q a hq hq0 (norm_pos_iff.mp ((norm_nonneg q).trans_lt hl))
      (F_annulus q a hq hq0 hl hu) (HR_annulus q a hq hq0 hl hu)

private lemma D_shift (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (a : ℂ) (ha : a ≠ 0) :
    D q (R q*a)=D q a/(a*Q q) := by
  have hQ0 : Q q ≠ 0 := pow_ne_zero 2 hq0
  unfold D
  rw [show -(R q*a*Q q)=R q*(-(a*Q q)) by ring,
    P_shift (R q) (-(a*Q q)) (squareDisk _ (squareDisk q hq))
      (pow_ne_zero 2 hQ0) (neg_ne_zero.mpr (mul_ne_zero ha hQ0))]
  ring

private theorem scaling_deriv_linear (f : ℂ → ℂ) (Q k x : ℂ)
    (hQ0 : Q ≠ 0) (hk0 : k ≠ 0) (hx0 : x ≠ 0)
    (hf : DifferentiableOn ℂ f {0}ᶜ)
    (hscale : ∀ w : ℂ, w ≠ 0 → f (Q * w) = f w / (w * k))
    (hfx : f x = 0) :
    deriv f (Q * x) = deriv f x / (Q * x * k) := by
  have hdx := (hf.differentiableAt (isOpen_compl_singleton.mem_nhds hx0)).hasDerivAt
  have hdQ := (hf.differentiableAt
    (isOpen_compl_singleton.mem_nhds (mul_ne_zero hQ0 hx0))).hasDerivAt
  have hl := hdQ.comp x ((hasDerivAt_id x).const_mul Q)
  have hden := (hasDerivAt_id x).mul_const k
  have hd0 : x * k ≠ 0 := mul_ne_zero hx0 hk0
  have hr : HasDerivAt (fun w : ℂ => f w / (w * k))
      (deriv f x / (x * k)) x := by
    convert hdx.div hden hd0 using 1 <;> (try rfl)
    rw [hfx]
    simp only [Pi.pow_apply, id]
    field_simp [hx0, hk0]
    <;> ring
  have he : (fun w : ℂ => f (Q * w)) =ᶠ[𝓝 x]
      (fun w : ℂ => f w / (w * k)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with w hw
    exact hscale w hw
  have hh := hl.deriv.symm.trans (he.deriv_eq.trans hr.deriv)
  simp only [mul_one] at hh
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero hQ0 hx0) hk0)).mpr
  have hh' := (eq_div_iff hd0).mp hh
  convert hh' using 1 <;> ring


private lemma D_base_zero (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    D q (-(1/Q q))=0 := by
  unfold D
  rw [show -(-(1/Q q)*Q q)=1 by field_simp [pow_ne_zero 2 hq0]]
  exact thetaPair_one212 _ (squareDisk _ (squareDisk q hq))

private lemma D_base_deriv (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    deriv (D q) (-(1/Q q)) ≠ 0 := by
  let c : ℂ := -(1/Q q)
  have hQ0 : Q q ≠ 0 := pow_ne_zero 2 hq0
  have hR := squareDisk _ (squareDisk q hq)
  have h1 : -(c*Q q)=1 := by dsimp only [c]; field_simp [hQ0]
  have hp := (thetaPair_differentiableAt212 (R q) 1 hR one_ne_zero).hasDerivAt
  rw [thetaPair_deriv_one212 (R q) hR] at hp
  have hp' : HasDerivAt (P (R q)) (-(pinf (R q) (R q)^2)) (-(c*Q q)) := by
    rw [h1]
    exact hp
  have hlin : HasDerivAt (fun a : ℂ => -(a*Q q)) (-(Q q)) c := by
    first | (have hsimpa_aux := ((hasDerivAt_id c).mul_const (Q q)).neg; simp only [one_mul] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := ((hasDerivAt_id c).mul_const (Q q)).neg; simp only [one_mul] at hsimpa_aux ⊢; exact hsimpa_aux) | exact ((hasDerivAt_id c).mul_const (Q q)).neg | (delta one_mul; simpa only [one_mul] using ((hasDerivAt_id c).mul_const (Q q)).neg) | simpa only [one_mul] using ((hasDerivAt_id c).mul_const (Q q)).neg
  have hd := hp'.comp c hlin
  change HasDerivAt (D q) _ c at hd
  change deriv (D q) c ≠ 0
  rw [hd.deriv]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2
    (eulerPochhammerInfinity_ne_zero _ hR))) (neg_ne_zero.mpr hQ0)

private lemma G_base_zero (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    G q (-(1/Q q))=0 := by
  let c : ℂ := -(1/Q q)
  have hQ0 : Q q ≠ 0 := pow_ne_zero 2 hq0
  have hc0 : c ≠ 0 := neg_ne_zero.mpr (div_ne_zero one_ne_zero hQ0)
  have hc : c*Q q= -1 := by dsimp only [c]; field_simp [hQ0]
  have hr : R q*c=c⁻¹ := by
    dsimp only [c,R]
    rw [inv_neg,one_div,inv_inv]
    field_simp [hQ0] <;> ring
  have hs := G_shift q hq hq0 c hc0
  rw [hr,G_inv q hq hq0 c hc0,hc] at hs
  have hs' : G q c= -G q c := by simpa only [div_neg,div_one] using hs
  change G q c=0
  linear_combination (1/2:ℂ)*hs'

private lemma all_zeros (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∀ a ∈ ({0}ᶜ : Set ℂ), D q a=0 → G q a=0 ∧ deriv (D q) a ≠ 0 := by
  intro a ha hz
  have ha0 : a ≠ 0 := ha
  have hQ0 : Q q ≠ 0 := pow_ne_zero 2 hq0
  have hR0 : R q ≠ 0 := pow_ne_zero 2 hQ0
  have hR := squareDisk _ (squareDisk q hq)
  let c : ℂ := -(1/Q q)
  have hc0 : c ≠ 0 := neg_ne_zero.mpr (div_ne_zero one_ne_zero hQ0)
  have hex : ∃ j : ℤ, -(a*Q q)=(R q)^j := by
    by_contra! h
    exact (thetaPair_ne_zero212 (R q) (-(a*Q q)) hR hR0
      (neg_ne_zero.mpr (mul_ne_zero ha0 hQ0)) h) hz
  obtain ⟨j,hj⟩ := hex
  have haeq : a=(R q)^j*c := by
    dsimp only [c]
    apply mul_right_cancel₀ hQ0
    field_simp [hQ0] <;> linear_combination -hj
  have hbase : D q c=0 ∧ G q c=0 ∧ deriv (D q) c ≠ 0 :=
    ⟨D_base_zero q hq hq0,G_base_zero q hq hq0,D_base_deriv q hq hq0⟩
  have hstep (w : ℂ) (hw : w ≠ 0) :
      (D q (R q*w)=0 ∧ G q (R q*w)=0 ∧ deriv (D q) (R q*w) ≠ 0) ↔
        (D q w=0 ∧ G q w=0 ∧ deriv (D q) w ≠ 0) := by
    have hd0 := mul_ne_zero hw hQ0
    have hdz : D q (R q*w)=0 ↔ D q w=0 := by rw [D_shift q hq hq0 w hw]; simp [hd0]
    have hgz : G q (R q*w)=0 ↔ G q w=0 := by rw [G_shift q hq hq0 w hw]; simp [hd0]
    constructor
    · rintro ⟨hd,hg,hder⟩
      have hd' := hdz.mp hd
      have hscale := scaling_deriv_linear (D q) (R q) (Q q) w hR0 hQ0 hw
        (D_diff q hq hq0) (D_shift q hq hq0) hd'
      refine ⟨hd',hgz.mp hg,?_⟩
      intro hzero
      rw [hscale,hzero,zero_div] at hder
      exact hder rfl
    · rintro ⟨hd,hg,hder⟩
      refine ⟨hdz.mpr hd,hgz.mpr hg,?_⟩
      rw [scaling_deriv_linear (D q) (R q) (Q q) w hR0 hQ0 hw
        (D_diff q hq hq0) (D_shift q hq hq0) hd]
      exact div_ne_zero hder (mul_ne_zero (mul_ne_zero hR0 hw) hQ0)
  have h := (orbit_predicate_transport212 (R q) c hR0 hc0
    (fun w => D q w=0 ∧ G q w=0 ∧ deriv (D q) w ≠ 0) hstep j).mpr hbase
  rw [← haeq] at h
  exact h.2

private lemma quotient_period (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (a : ℂ) (ha : a ≠ 0) :
    regularizedQuotient212 (G q) (D q) (R q*a) =
      regularizedQuotient212 (G q) (D q) a := by
  have hQ0 : Q q ≠ 0 := pow_ne_zero 2 hq0
  have hR0 : R q ≠ 0 := pow_ne_zero 2 hQ0
  have hd0 := mul_ne_zero ha hQ0
  by_cases hz : D q a=0
  · obtain ⟨hg,hder⟩ := all_zeros q hq hq0 a ha hz
    have hRz : D q (R q*a)=0 := by rw [D_shift q hq hq0 a ha,hz,zero_div]
    simp only [regularizedQuotient212,if_pos hz,if_pos hRz]
    rw [scaling_deriv_linear (G q) (R q) (Q q) a hR0 hQ0 ha
      (G_diff q hq hq0) (G_shift q hq hq0) hg,
      scaling_deriv_linear (D q) (R q) (Q q) a hR0 hQ0 ha
      (D_diff q hq hq0) (D_shift q hq hq0) hz]
    field_simp [hR0,ha,hQ0,hder] <;> ring
  · have hRz : D q (R q*a) ≠ 0 := by
      rw [D_shift q hq hq0 a ha]
      exact div_ne_zero hz hd0
    simp only [regularizedQuotient212,if_neg hz,if_neg hRz]
    rw [G_shift q hq hq0 a ha,D_shift q hq hq0 a ha]
    field_simp [ha,hQ0,hz] <;> ring

private lemma psi_product (q : ℂ) (hq : ‖q‖ < 1) :
    psi q=pinf (R q) (R q)*pinf (-q) (Q q) := by
  have hp : psi q=pinf (Q q) (Q q)*pinf (-q) q := by
    change RNotes.PartII.Chapter01.Entry_1_6_6.psi q=_
    exact RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct q hq
  have hs : pinf (-q) q=pinf (-q) (Q q)*pinf ((-q)*q) (Q q) :=
    qPochhammerInfinity_even_odd (-q) q hq
  rw [show (-q)*q= -(Q q) by unfold Q; ring] at hs
  have hm : pinf (Q q) (Q q)*pinf (-(Q q)) (Q q)=pinf (R q) (R q) :=
    qPochhammerInfinity_mul_neg (Q q) (Q q) (squareDisk q hq)
  rw [hp,hs]
  calc
    _ = (pinf (Q q) (Q q)*pinf (-(Q q)) (Q q))*pinf (-q) (Q q) := by ring
    _ = _ := by rw [hm]

private lemma G_value (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    G q (-1)=(psi q/pinf q (Q q))*D q (-1) := by
  have hQ := squareDisk q hq
  have hR := squareDisk (Q q) hQ
  have hQ0 : Q q ≠ 0 := pow_ne_zero 2 hq0
  have hE0 : pinf (R q) (R q) ≠ 0 := eulerPochhammerInfinity_ne_zero (R q) hR
  have hB0 : pinf q (Q q) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (Q q) hq hQ
  have hP1 : P (R q) (-(-1:ℂ))=0 := by
    rw [neg_neg]
    exact thetaPair_one212 _ hR
  have hFC : FC q (-1)=pinf (R q) (R q)^2 := by
    unfold FC clearPair
    rw [neg_neg,product_one_zero _ hR,O_one]
    simp [u,show -(R q/(-1:ℂ))=R q by ring] <;> ring
  have hP2 : P (Q q) ((-1:ℂ)*q)=pinf (-q) (Q q)^2 := by
    rw [neg_one_mul,P_eq,show Q q/(-q)=-q by unfold Q; field_simp [hq0] <;> ring]
    ring
  have hD : D q (-1)=pinf (Q q) (R q)^2 := by
    unfold D
    rw [neg_one_mul,neg_neg,P_eq,show R q/Q q=Q q by unfold R Q; field_simp [hq0] <;> ring]
    ring
  have hm := qPochhammerInfinity_mul_neg q (Q q) hQ
  change pinf q (Q q)*pinf (-q) (Q q)=pinf (Q q) (R q) at hm
  unfold G
  rw [hP1,hFC,hP2,mul_zero,add_zero,hD,psi_product q hq]
  change pinf (Q q) (R q)/pinf (R q) (R q)*pinf (R q) (R q)^2*
    pinf (-q) (Q q)^2 =
      (pinf (R q) (R q)*pinf (-q) (Q q)/pinf q (Q q))*pinf (Q q) (R q)^2
  rw [← hm]
  field_simp [hE0,hB0] <;> ring

private lemma D_value_ne (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) : D q (-1) ≠ 0 := by
  have hQ := squareDisk q hq
  have hR := squareDisk (Q q) hQ
  unfold D
  rw [neg_one_mul,neg_neg,P_eq,show R q/Q q=Q q by unfold R Q; field_simp [hq0] <;> ring]
  exact mul_ne_zero (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hQ hR)
    (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hQ hR)

private lemma G_identity (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0) :
    G q a=(psi q/pinf q (Q q))*D q a := by
  let f := regularizedQuotient212 (G q) (D q)
  have hd : DifferentiableOn ℂ f {0}ᶜ :=
    regularizedQuotient_differentiableOn212 _ _ _ isOpen_compl_singleton
      (G_diff q hq hq0) (D_diff q hq hq0) (all_zeros q hq hq0)
  obtain ⟨c,hc⟩ := qperiodic_holomorphic_const212 (R q)
    (squareDisk _ (squareDisk q hq)) (pow_ne_zero 2 (pow_ne_zero 2 hq0)) f
    (fun z hz => hd.differentiableAt (isOpen_compl_singleton.mem_nhds hz))
    (quotient_period q hq hq0)
  have hval : f (-1)=psi q/pinf q (Q q) := by
    unfold f regularizedQuotient212
    rw [if_neg (D_value_ne q hq hq0),G_value q hq hq0]
    field_simp [D_value_ne q hq hq0]
  have hconst : c=psi q/pinf q (Q q) := (hc (-1) (by norm_num)).symm.trans hval
  by_cases hz : D q a=0
  · rw [(all_zeros q hq hq0 a ha hz).1,hz,mul_zero]
  · have hh := hc a ha
    change regularizedQuotient212 (G q) (D q) a=c at hh
    rw [regularizedQuotient212,if_neg hz,hconst] at hh
    exact (div_eq_iff hz).mp hh

/-! Transfer back to the exact two printed unilateral series. -/
private lemma first_source (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hf : Regular (Q q) a) :
    C (Q q)*F (Q q) a =
      ∑' n : ℕ,((-1:ℂ)^n*poch (q^2) (q^4) n*q^(2*n^2)/
        (poch (-a) (q^4) (n+1)*poch (-(q^4/a)) (q^4) n)) := by
  have hd : Entry_12_2_1.Domain (Q q) a :=
    ⟨squareDisk q hq,pow_ne_zero 2 hq0,ha,fun j => by
      simpa only [base_zpow] using hf j⟩
  have h := Entry_12_2_1.entry_12_2_1 (Q q) a hd
  change C (Q q)*(∑' j : ℤ,(Q q)^(2*j^2+j)/(1+a*(Q q)^(2*j))) = _ at h
  have he : (∑' j : ℤ,(Q q)^(2*j^2+j)/(1+a*(Q q)^(2*j)))=F (Q q) a := by
    unfold F fTerm W
    simp only [base_zpow]
  rw [he] at h
  simpa only [Q,show (q^2)^2=q^4 by ring,← pow_mul] using h

private lemma H_source (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hr : HR q a) :
    H q a=∑' n : ℕ,((-1:ℂ)^n*
      (q^((n+1)^2)/(1-a*q^(2*n+1))+q^((n+1)^2)/(a-q^(2*n+1)))) := by
  obtain ⟨hp,hn⟩ := (summable_split1243 (hTerm q a)).mp
    (H_summable q a hq hq0 ha hr)
  unfold H
  rw [tsum_of_nat_of_neg_add_one hp hn,← hp.tsum_add hn]
  apply tsum_congr
  intro n
  rw [h_pos q a hq0,h_neg q a hq0 hr]
  have hx : q*(Q q)^n=q^(2*n+1) := by unfold Q; rw [← pow_mul,pow_succ'] <;> ring
  rw [hx]
  unfold hw
  ring

private lemma second_source (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hr : HR q a) :
    (1+1/a)*(∑' n : ℕ,poch (-q) q (2*n)*q^(n+1)/
      (poch (a*q) (q^2) (n+1)*poch (q/a) (q^2) (n+1))) = (1/Phi q)*H q a := by
  have hd : Entry_12_3_9.Domain q a := ⟨hq,hq0,ha,fun j => by
    simpa only [X_pow q hq0] using hr j⟩
  have h := Entry_12_3_9.entry_12_3_9 q a hd
  rw [H_source q a hq hq0 ha hr]
  exact h

private lemma zero_case (a : ℂ) : RNotes.PartI.Chapter12.entry_12_4_3 0 a := by
  unfold RNotes.PartI.Chapter12.entry_12_4_3
  rintro ⟨_,ha,hden⟩
  have ha1 : 1+a ≠ 0 := by simpa using (hden 0).1
  have hE : pinf 0 0=1 := by simp [qPochhammerInfinity,qPochhammerFactor]
  have hA : pinf (-a) 0=1+a := by
    rw [product_head (-a) 0 (by norm_num),mul_zero,hE,mul_one,sub_neg_eq_add]
  have hpsi : psi 0=1 := by rw [psi_product 0 (by norm_num)]; simp [Q,R,hE]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_pow (by decide : (4:ℕ) ≠ 0),
    mul_zero,zero_div,neg_zero,zero_add,hE,hA,hpsi,mul_one,one_mul]
  have hs : (∑' n : ℕ,(-1:ℂ)^n*poch 0 0 n*(0:ℂ)^(2*n^2)/
      (poch (-a) 0 (n+1)*poch 0 0 n))=1/(1+a) := by
    rw [tsum_eq_single (0:ℕ)]
    · simp [poch,Upstream.finiteQPoch_succ,Upstream.finiteQPoch_zero]
    · intro n hn
      simp [zero_pow (mul_ne_zero (by decide : (2:ℕ) ≠ 0) (pow_ne_zero 2 hn))]
  have ht : (∑' n : ℕ,poch 0 0 (2*n)*(0:ℂ)^(n+1)/
      (poch 0 0 (n+1)*poch 0 0 (n+1)))=0 := by simp [pow_succ]
  rw [hs,ht]
  simp

/-- Entry 12.4.3: `entry_12_4_3` holds for all parameters. -/
theorem entry_12_4_3 (q a : ℂ) : RNotes.PartI.Chapter12.entry_12_4_3 q a := by
  by_cases hq0 : q=0
  · subst q
    exact zero_case a
  unfold RNotes.PartI.Chapter12.entry_12_4_3
  rintro ⟨hq,ha,hden⟩
  change ‖q‖ < 1 at hq
  have hQ := squareDisk q hq
  have hR := squareDisk (Q q) hQ
  have hQ0 : Q q ≠ 0 := pow_ne_zero 2 hq0
  have hR0 : R q ≠ 0 := pow_ne_zero 2 hQ0
  have hP1 : P (R q) (-a) ≠ 0 := by
    rw [P_eq,div_neg]
    apply mul_ne_zero
    · apply PF.pinf_ne_zero_of a (R q) hR
      intro k
      simpa only [R_eq,← pow_mul] using (hden k).1
    · apply PF.pinf_ne_zero_of (R q/a) (R q) hR
      intro k
      have he : (R q/a)*(R q)^k=q^(4*k+4)/a := by
        rw [R_eq,← pow_mul,pow_add]
        ring
      rw [he]
      exact (hden k).2.1
  have hP2 : P (Q q) (a*q) ≠ 0 := by
    rw [P_eq,show Q q/(a*q)=q/a by unfold Q; field_simp [ha,hq0] <;> ring]
    apply mul_ne_zero
    · apply qPochhammerInfinity_ne_zero _ _ hQ
      intro k
      rw [qPochhammerFactor,show (a*q)*(Q q)^k=a*q^(2*k+1) by
        unfold Q; rw [← pow_mul,pow_succ']; ring]
      exact (hden k).2.2.1
    · apply qPochhammerInfinity_ne_zero _ _ hQ
      intro k
      rw [qPochhammerFactor,show (q/a)*(Q q)^k=q^(2*k+1)/a by
        unfold Q; rw [← pow_mul,pow_succ']; ring]
      exact (hden k).2.2.2
  have hf : Regular (Q q) a := by
    intro j hj
    apply hP1
    rw [hj,neg_neg]
    exact P_orbit_zero (R q) hR hR0 j
  have hh : HR q a := by
    intro j hj
    apply hP2
    rw [hj,show X q j*q=(Q q)^(j+1) by
      unfold X; rw [zpow_add₀ hQ0,zpow_one]; unfold Q; ring]
    exact P_orbit_zero (Q q) hQ hQ0 (j+1)
  have hG := G_identity q a hq hq0 ha
  rw [G_eq q a hq hq0 ha hf hh] at hG
  have hmain := (eq_div_iff (mul_ne_zero hP1 hP2)).2 hG
  have hD : D q a=pinf (-(a*q^2)) (q^4)*pinf (-(q^2/a)) (q^4) := by
    unfold D
    rw [P_eq,show R q/(-(a*Q q))= -(q^2/a) by unfold R Q; field_simp [ha,hq0] <;> ring,R_eq]
  have hP1eq : P (R q) (-a)=pinf (-a) (q^4)*pinf (-(q^4/a)) (q^4) := by
    rw [P_eq,div_neg,R_eq]
  have hP2eq : P (Q q) (a*q)=pinf (a*q) (q^2)*pinf (q/a) (q^2) := by
    rw [P_eq,show Q q/(a*q)=q/a by unfold Q; field_simp [ha,hq0] <;> ring]
  rw [hD,hP1eq,hP2eq] at hmain
  unfold A at hmain
  rw [first_source q a hq hq0 ha hf,← second_source q a hq hq0 ha hh] at hmain
  convert hmain using 1 <;> unfold Q <;> ring

end

end RNotes.PartI.Chapter12.Entry_12_4_3


