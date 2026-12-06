-- Prove2me | Definitions.hex_45.hex_09.Def_RNotes_PartI_Chapter12_Entry_12_4_1
-- name    : RNotes_PartI_Chapter12_Entry_12_4_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:51:38.110248+00:00
-- url     : https://prove2.me/theorems/45095deb-0852-5083-a218-b870bcd0bc08
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_4_1
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_4_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 28 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_4_1 of the rnote repository at 10f18208.

import Definitions.hex_2e.hex_67.Def_RNotes_PartI_Chapter12_Statements
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_6b.hex_ad.Def_RNotes_Foundation_CircleCoefficient

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 12.4.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 12.4.1.
The statement is the proposition `RNotes.PartI.Chapter12.entry_12_4_1` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter12.Entry_12_4_1

open RNotes RNotes.PartI.Chapter12
open RNotes.PartII.Chapter03.RamanujanOnePsiOne
open Complex Real
open scoped BigOperators Real Topology

noncomputable section

private abbrev pp := RNotes.qPochhammerInfinity

private def P (q a : ℂ) : ℂ :=
  pp (a*q) (q^2) * pp (q/a) (q^2) * pp (q^2) (q^2)

private def t (q a : ℂ) (n : ℤ) : ℂ :=
  (-a)^n * q^(n^2)

private def d (q a : ℂ) (n : ℤ) : ℂ :=
  -t q a (-1-n)

private def c (q a : ℂ) (n : ℤ) : ℂ :=
  (1-a*q^(2*n+1))⁻¹

private theorem disk_sq (q : ℂ) (hq : ‖q‖ < 1) : ‖q^2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by decide)

private theorem odd_power (q a : ℂ) (hq0 : q ≠ 0) (n : ℤ) :
    (a*q)*(q^2)^n = a*q^(2*n+1) := by
  have he : (q^(2:ℕ))^n = q^((2:ℤ)*n) := by
    rw [← zpow_natCast q 2, ← zpow_mul] <;> norm_num
  rw [he, mul_assoc, ← zpow_one_add₀ hq0,
    show (1:ℤ)+2*n = 2*n+1 by ring]

private theorem pow_ne_one_int (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (k : ℤ) (hk : k ≠ 0) : q^k ≠ 1 := by
  cases k with
  | ofNat n =>
    change q^n ≠ 1
    have hn : n ≠ 0 := by
      intro he
      subst n
      exact hk rfl
    intro he
    have h : ‖q^n‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq hn
    rw [he, norm_one] at h
    exact (lt_irrefl 1) h
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega,
      zpow_neg, zpow_natCast]
    intro he
    have hpow : q^(n+1) = 1 := by
      have hh := congrArg Inv.inv he
      simpa using hh
    have h : ‖q^(n+1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [hpow, norm_one] at h
    exact (lt_irrefl 1) h

private theorem one_poles (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∀ n : ℤ, (1:ℂ)*q^(2*n+1) ≠ 1 := by
  intro n
  rw [one_mul]
  exact pow_ne_one_int q hq hq0 _ (by omega)

private theorem theta_eq_ram (x y : ℂ) :
    RNotes.PartI.Chapter12.theta x y = ramanujanTheta x y := by
  unfold RNotes.PartI.Chapter12.theta ramanujanTheta
  apply tsum_congr
  intro n
  change x ^ thetaForwardInteger n * y ^ thetaBackwardInteger n =
    x ^ thetaForwardExponent n * y ^ thetaBackwardExponent n
  rw [← thetaForwardExponent_cast n, ← thetaBackwardExponent_cast n,
    zpow_natCast, zpow_natCast]

private theorem theta_args_prod (q a : ℂ) (ha : a ≠ 0) :
    (-(a*q)) * (-(q/a)) = q^2 := by
  field_simp [ha] <;> ring

private theorem theta_eq_P (q a : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (ha : a ≠ 0) :
    RNotes.PartI.Chapter12.theta (-(a*q)) (-(q/a)) = P q a := by
  have hprod := theta_args_prod q a ha
  rw [theta_eq_ram, ramanujanTheta_eq_thetaProduct _ _
    (neg_ne_zero.mpr (mul_ne_zero ha hq0))
    (neg_ne_zero.mpr (div_ne_zero hq0 ha))
    (by rw [hprod]; exact disk_sq q hq)]
  simp only [ramanujanThetaProduct, neg_neg, hprod, P]

private theorem ram_term_eq_t (q a : ℂ) (hq0 : q ≠ 0) (ha : a ≠ 0)
    (n : ℤ) :
    ramanujanThetaTerm (-(a*q)) (-(q/a)) n = t q a n := by
  have h := thetaTerm_eq_jacobiTerm_of_sq (-(a*q)) (-(q/a)) q
    (neg_ne_zero.mpr (mul_ne_zero ha hq0))
    (neg_ne_zero.mpr (div_ne_zero hq0 ha))
    (theta_args_prod q a ha).symm n
  rw [show -(a*q)/q = -a by field_simp [hq0]] at h
  exact h

private theorem t_summable (q a : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (ha : a ≠ 0) : Summable (t q a) := by
  have h := thetaSummable_of_norm_mul_lt_one (-(a*q)) (-(q/a))
    (by rw [theta_args_prod q a ha]; exact disk_sq q hq)
  change Summable (ramanujanThetaTerm (-(a*q)) (-(q/a))) at h
  exact h.congr (ram_term_eq_t q a hq0 ha)

private theorem t_sum (q a : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (ha : a ≠ 0) :
    (∑' n : ℤ, t q a n) = P q a := by
  rw [← theta_eq_P q a hq hq0 ha, theta_eq_ram, ramanujanTheta]
  exact tsum_congr (fun n => (ram_term_eq_t q a hq0 ha n).symm)

private theorem phi_eq_P (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    RNotes.PartI.Chapter12.phi (-q) = P q 1 := by
  calc
    RNotes.PartI.Chapter12.phi (-q) = ramanujanTheta (-q) (-q) := by
      unfold RNotes.PartI.Chapter12.phi ramanujanTheta
      apply tsum_congr
      intro n
      have hh := thetaTerm_eq_jacobiTerm_of_sq (-q) (-q) (-q)
        (neg_ne_zero.mpr hq0) (neg_ne_zero.mpr hq0)
        (by ring) n
      rw [div_self (neg_ne_zero.mpr hq0), one_zpow, one_mul] at hh
      exact hh.symm
    _ = RNotes.PartI.Chapter12.theta (-q) (-q) := (theta_eq_ram _ _).symm
    _ = P q 1 := by
      simpa only [one_mul, div_one] using
        theta_eq_P q 1 hq hq0 (one_ne_zero : (1:ℂ) ≠ 0)

-- The finite denominator hypotheses needed for the full Kronecker annulus.
private theorem regular_factors (b Q : ℂ) (hb : b ≠ 0)
    (hp : ∀ n : ℤ, 1-b*Q^n ≠ 0) :
    (∀ n : ℕ, qPochhammerFactor (b*Q) Q n ≠ 0) ∧
    (∀ n : ℕ, qPochhammerFactor (Q/b) Q n ≠ 0) := by
  constructor
  · intro n
    have h := hp ((n+1:ℕ):ℤ)
    rw [zpow_natCast] at h
    unfold qPochhammerFactor
    rw [show b*Q*Q^n = b*Q^(n+1) by rw [pow_succ]; ring]
    exact h
  · intro n
    have h := hp (-((n+1:ℕ):ℤ))
    rw [zpow_neg, zpow_natCast] at h
    unfold qPochhammerFactor
    rw [show Q/b*Q^n = Q^(n+1)/b by rw [pow_succ]; ring]
    intro he
    have he' : Q^(n+1) = b := by
      have hh := (div_eq_iff hb).mp (sub_eq_zero.mp he).symm
      simpa using hh
    apply h
    rw [he']
    simp [hb]

-- Entry 4.2.2's Kronecker proof, with finite factor regularity in place of
-- its two extra norm restrictions on b.
private theorem kronecker_regular (b Q z : ℂ)
    (hb : b ≠ 0) (hQ0 : Q ≠ 0) (hQ : ‖Q‖ < 1)
    (hz0 : z ≠ 0) (hz : ‖z‖ < 1) (hQz : ‖Q/z‖ < 1)
    (hp : ∀ n : ℤ, 1-b*Q^n ≠ 0) :
    HasSum (fun n : ℤ => (1-b)/(1-b*Q^n)*z^n)
      (productValue b (b*Q) Q z) := by
  have hD : Domain b (b*Q) Q z := by
    refine ⟨hQ,hz,?_,hb,mul_ne_zero hb hQ0,hQ0,hz0⟩
    rw [show b*Q/(b*z) = Q/z by field_simp [hb,hz0]]
    exact hQz
  have hf := regular_factors b Q hb hp
  have hden : DenominatorAdmissible b (b*Q) Q :=
    ⟨finiteQPoch_ne_zero_of_factors (b*Q) Q hf.1,
      finiteQPoch_ne_zero_of_factors (Q/b) Q hf.2⟩
  have hpos := (positiveTerm_summable hD hden).hasSum
  have hneg := (negativeTerm_summable hD hden).hasSum
  have hsum := onePsiOne hD hden
  have e1 (n : ℕ) : positiveTerm b (b*Q) Q z n =
      (1-b)/(1-b*Q^(n:ℤ))*z^(n:ℤ) := by
    unfold positiveTerm
    rw [zpow_natCast,zpow_natCast]
    have hd := hp (n:ℤ)
    rw [zpow_natCast] at hd
    have he := RNotes.PartIII.Chapter04.Entry_4_2_2.fq_shift' b Q n
    have hratio : Upstream.finiteQPoch b Q n /
        Upstream.finiteQPoch (b*Q) Q n = (1-b)/(1-b*Q^n) :=
      (div_eq_div_iff (hden.1 n) hd).mpr he
    rw [hratio]
  have e2 (m : ℕ) : negativeTerm b (b*Q) Q z m =
      (1-b)/(1-b*Q^(-((m:ℤ)+1)))*z^(-((m:ℤ)+1)) := by
    unfold negativeTerm
    rw [show -((m:ℤ)+1) = -((m+1:ℕ):ℤ) by push_cast; ring,
      zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,
      show Q/(b*Q) = b⁻¹ by field_simp [hb,hQ0],
      show b*Q/(b*z) = Q/z by field_simp [hb,hz0]]
    have hA := hden.2 m
    have hA' := hden.2 (m+1)
    have hfront : Upstream.finiteQPoch b⁻¹ Q (m+1) =
        (1-b⁻¹)*Upstream.finiteQPoch (Q/b) Q m := by
      rw [Upstream.finiteQPoch_succ,
        RNotes.PartIII.Chapter04.Entry_4_2_2.fq_shift',
        show b⁻¹*Q = Q/b by ring]
    have hlast : Upstream.finiteQPoch (Q/b) Q (m+1) =
        Upstream.finiteQPoch (Q/b) Q m*(1-Q/b*Q^m) :=
      Upstream.finiteQPoch_succ _ _ _
    have hne : 1-b*(Q^(m+1))⁻¹ ≠ 0 := by
      simpa only [zpow_neg,zpow_natCast] using hp (-((m+1:ℕ):ℤ))
    have hne2 : 1-Q/b*Q^m ≠ 0 := hf.2 m
    have hqp := pow_ne_zero (m+1) hQ0
    have hzp := pow_ne_zero (m+1) hz0
    rw [hfront,hlast,div_pow]
    have hQm : Q/b*Q^m = Q^(m+1)/b := by rw [pow_succ]; ring
    rw [hQm] at hne2 ⊢
    have hcancel (u v x y F : ℂ) (hv : v ≠ 0) (hy : y ≠ 0) (hF : F ≠ 0) :
        u*F/(F*v)*(x/y) = u*x/v*y⁻¹ := by
      field_simp [hv,hy,hF] <;> ring
    have hratio (x : ℂ) (hx : x ≠ 0) (h1 : 1-x/b ≠ 0)
        (h2 : 1-b*x⁻¹ ≠ 0) :
        (1-b⁻¹)*x/(1-x/b) = (1-b)/(1-b*x⁻¹) := by
      apply (div_eq_div_iff h1 h2).mpr
      field_simp [hb,hx] <;> ring
    rw [hcancel _ _ _ _ _ hne2 hzp hA, hratio _ hqp hne2 hne]
  rw [← hsum]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · convert hpos using 1 <;> (try rfl)
    funext n
    exact (e1 n).symm
  · convert hneg using 1 <;> (try rfl)
    funext m
    rw [e2 m]

private theorem regular_poles (q a : ℂ) (hq0 : q ≠ 0)
    (hp : ∀ n : ℤ, a*q^(2*n+1) ≠ 1) :
    ∀ n : ℤ, 1-(a*q)*(q^2)^n ≠ 0 := by
  intro n
  rw [odd_power q a hq0 n]
  exact sub_ne_zero.mpr (Ne.symm (hp n))

private theorem P_ne_zero (q a : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (ha : a ≠ 0) (hp : ∀ n : ℤ, a*q^(2*n+1) ≠ 1) :
    P q a ≠ 0 := by
  have hQ := disk_sq q hq
  have hreg := regular_poles q a hq0 hp
  have h1 : pp (a*q) (q^2) ≠ 0 := by
    apply qPochhammerInfinity_ne_zero _ _ hQ
    intro n
    have hh := hreg (n:ℤ)
    rw [zpow_natCast] at hh
    exact hh
  have h2 : pp (q/a) (q^2) ≠ 0 := by
    rw [← show q^2/(a*q) = q/a by field_simp [ha,hq0] <;> ring]
    exact qPochhammerInfinity_ne_zero _ _ hQ
      (regular_factors (a*q) (q^2) (mul_ne_zero ha hq0) hreg).2
  exact mul_ne_zero (mul_ne_zero h1 h2) (eulerPochhammerInfinity_ne_zero _ hQ)

-- Multiplying the Kronecker kernel by its theta denominator leaves a
-- symmetric product in a*z, with no restriction on the norm of a.
private theorem scaled_kernel (q a z : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hp : ∀ n : ℤ, a*q^(2*n+1) ≠ 1)
    (hz0 : z ≠ 0) (hz : ‖z‖ < 1) (hQz : ‖q^2/z‖ < 1) :
    HasSum (fun n : ℤ => (P q a * c q a n)*z^n)
      (pp (q^2) (q^2)^2 * P q (a*z) /
        (pp z (q^2)*pp (q^2/z) (q^2))) := by
  have hQ := disk_sq q hq
  have hreg := regular_poles q a hq0 hp
  have h0 : 1-a*q ≠ 0 := by simpa using hreg 0
  have hraw := kronecker_regular (a*q) (q^2) z
    (mul_ne_zero ha hq0) (pow_ne_zero _ hq0) hQ hz0 hz hQz hreg
  have hscaled : HasSum (fun n : ℤ => (P q a*c q a n)*z^n)
      (P q a/(1-a*q)*productValue (a*q) ((a*q)*q^2) (q^2) z) := by
    apply HasSum.congr_fun (hraw.mul_left (P q a/(1-a*q)))
    intro n
    symm
    change P q a/(1-a*q)*((1-a*q)/(1-(a*q)*(q^2)^n)*z^n) =
      (P q a*c q a n)*z^n
    rw [odd_power q a hq0 n,c]
    have hcancel (u v w x : ℂ) (hv : v ≠ 0) (hw : w ≠ 0) :
        u/v*(v/w*x) = (u*w⁻¹)*x := by
      field_simp [hv,hw] <;> ring
    exact hcancel _ _ _ _ h0 (sub_ne_zero.mpr (Ne.symm (hp n)))
  have hhead : pp (a*q) (q^2) =
      (1-a*q)*pp ((a*q)*q^2) (q^2) := by
    simpa [Upstream.finiteQPoch_succ,Upstream.finiteQPoch_zero] using
      qPochhammerInfinity_eq_finite_mul_shift (a*q) (q^2) hQ 1
  have hf := regular_factors (a*q) (q^2) (mul_ne_zero ha hq0) hreg
  have hB := qPochhammerInfinity_ne_zero _ _ hQ hf.1
  have hQA := qPochhammerInfinity_ne_zero _ _ hQ hf.2
  have hZ := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one z (q^2) hz hQ
  have hQZ := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
    (q^2/z) (q^2) hQz hQ
  have heQA : q^2/(a*q) = q/a := by field_simp [ha,hq0] <;> ring
  rw [heQA] at hQA
  have he : P q a/(1-a*q)*productValue (a*q) ((a*q)*q^2) (q^2) z =
      pp (q^2) (q^2)^2*P q (a*z)/(pp z (q^2)*pp (q^2/z) (q^2)) := by
    unfold P productValue
    rw [show (a*q)*q^2/(a*q) = q^2 by field_simp [ha,hq0],
      show (a*q)*z = (a*z)*q by ring,
      show q^2/((a*z)*q) = q/(a*z) by field_simp [ha,hq0,hz0] <;> ring,
      show (a*q)*q^2/((a*z)*q) = q^2/z by field_simp [ha,hq0,hz0] <;> ring,
      heQA,hhead]
    have hcancel (H B A E U V Z W : ℂ)
        (hH : H ≠ 0) (hB' : B ≠ 0) (hA' : A ≠ 0)
        (hZ' : Z ≠ 0) (hW : W ≠ 0) :
        (H*B*A*E)/H*(E*E*U*V/(B*A*Z*W)) =
          E^2*(U*V*E)/(Z*W) := by
      field_simp [hH,hB',hA',hZ',hW] <;> ring
    exact hcancel (1-a*q) (pp ((a*q)*q^2) (q^2)) (pp (q/a) (q^2))
      (pp (q^2) (q^2)) (pp ((a*z)*q) (q^2)) (pp (q/(a*z)) (q^2))
      (pp z (q^2)) (pp (q^2/z) (q^2)) h0 hB hQA hZ hQZ
  rw [he] at hscaled
  exact hscaled

private theorem d_term (q a z : ℂ) (hz0 : z ≠ 0) (n : ℤ) :
    d q a n*z^(-n) = (-z)*t q (a*z) (-1-n) := by
  unfold d t
  rw [show -(a*z) = (-a)*z by ring,mul_zpow,
    show -n = 1+(-1-n) by ring,zpow_add₀ hz0,zpow_one]
  ring

private theorem d_summable (q a z : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (ha : a ≠ 0) (hz0 : z ≠ 0) :
    Summable (fun n : ℤ => d q a n*z^(-n)) := by
  have hs := (t_summable q (a*z) hq hq0 (mul_ne_zero ha hz0)).mul_left (-z)
  have h := (Equiv.subLeft (-1:ℤ)).summable_iff.mpr hs
  exact h.congr (fun n => by
    first
      | exact (d_term q a z hz0 n).symm
      | simpa only [Equiv.subLeft_apply] using (d_term q a z hz0 n).symm)

private theorem d_series (q a z : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (ha : a ≠ 0) (hz0 : z ≠ 0) :
    (∑' n : ℤ, d q a n*z^(-n)) = (-z)*P q (a*z) := by
  calc
    _ = ∑' n : ℤ, (-z)*t q (a*z) (-1-n) :=
      tsum_congr (d_term q a z hz0)
    _ = ∑' n : ℤ, (-z)*t q (a*z) n :=
      (Equiv.subLeft (-1:ℤ)).tsum_eq (fun n => (-z)*t q (a*z) n)
    _ = _ := by rw [tsum_mul_left,t_sum q (a*z) hq hq0 (mul_ne_zero ha hz0)]

-- A reusable two-series version of the existing circle-coefficient lemma.
private theorem ct_product (D B : ℤ → ℂ) {r : ℝ} (hr : 0 < r)
    (hd : Summable (fun k : ℤ => ‖D k‖*r^(-k)))
    (hb : Summable (fun n : ℤ => ‖B n‖*r^n)) :
    (∮ z in C(0,r), ((∑' k : ℤ, D k*z^(-k))*
      (∑' n : ℤ, B n*z^n))*z⁻¹) =
      2*Real.pi*Complex.I*(∑' k : ℤ, D k*B k) := by
  have hsP : Summable (fun p : ℤ × ℤ => ‖D p.1*B p.2‖*r^(p.2-p.1)) := by
    have h := Summable.mul_of_nonneg hd hb (fun k => by positivity)
      (fun n => by positivity)
    refine h.congr fun p => ?_
    rw [norm_mul,zpow_sub₀ hr.ne',div_eq_mul_inv,← zpow_neg]
    ring
  have hdiag : (∑' p : ℤ × ℤ, if p.2-p.1=0 then D p.1*B p.2 else 0) =
      ∑' k : ℤ, D k*B k := by
    have hs : Summable (fun p : ℤ × ℤ =>
        if p.2-p.1=0 then D p.1*B p.2 else 0) := by
      refine Summable.of_norm_bounded hsP fun p => ?_
      split_ifs with h
      · rw [h,zpow_zero,mul_one]
      · rw [norm_zero]; positivity
    rw [hs.tsum_prod]
    refine tsum_congr fun k => ?_
    rw [tsum_eq_single k (fun n hn => if_neg (by omega))]
    simp
  rw [← hdiag,← RNotes.Foundation.CircleCoefficient.circle_coeff_gen
    (fun p : ℤ × ℤ => D p.1*B p.2) (fun p => p.2-p.1) hr hsP]
  apply circleIntegral.integral_congr hr.le
  intro z hz
  have hzr : ‖z‖ = r := by simpa using hz
  have hz0 : z ≠ 0 := by
    intro h
    rw [h,norm_zero] at hzr
    exact hr.ne' hzr.symm
  have hf : Summable (fun k : ℤ => ‖D k*z^(-k)‖) :=
    hd.congr fun k => by rw [norm_mul,norm_zpow,hzr]
  have hg : Summable (fun n : ℤ => ‖B n*z^n‖) :=
    hb.congr fun n => by rw [norm_mul,norm_zpow,hzr]
  simp only
  rw [tsum_mul_tsum_of_summable_norm hf hg]
  congr 1
  refine tsum_congr fun p => ?_
  rw [zpow_sub₀ hz0,zpow_neg]
  field_simp [hz0] <;> ring

private theorem diagonal_identity (q a : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (ha : a ≠ 0)
    (hp : ∀ n : ℤ, a*q^(2*n+1) ≠ 1) :
    (∑' n : ℤ, d q 1 n*(P q a*c q a n)) =
      ∑' n : ℤ, d q a n*(P q 1*c q 1 n) := by
  let r : ℝ := ‖q‖
  have hr0 : 0 < r := norm_pos_iff.mpr hq0
  have hr1 : r < 1 := hq
  have hrC : (r:ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hqr : ‖q^2‖ < r := by
    rw [norm_pow]
    change r^2 < r
    nlinarith [mul_pos hr0 (sub_pos.mpr hr1)]
  have hrn : ‖(r:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0]
    exact hr1
  have hqr' : ‖q^2/(r:ℂ)‖ < 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0,
      div_lt_one hr0]
    exact hqr
  have hp1 := one_poles q hq hq0
  have hd (s : ℂ) (hs : s ≠ 0) :
      Summable (fun n : ℤ => ‖d q s n‖*r^(-n)) := by
    have h := (summable_norm_iff (E := ℂ)).mpr
      (d_summable q s (r:ℂ) hq hq0 hs hrC)
    refine h.congr fun n => ?_
    rw [norm_mul,norm_zpow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0]
  have hb (s : ℂ) (hs : s ≠ 0) (hsp : ∀ n : ℤ, s*q^(2*n+1) ≠ 1) :
      Summable (fun n : ℤ => ‖P q s*c q s n‖*r^n) := by
    have h := (summable_norm_iff (E := ℂ)).mpr
      (scaled_kernel q s (r:ℂ) hq hq0 hs hsp hrC hrn hqr').summable
    refine h.congr fun n => ?_
    rw [norm_mul,norm_zpow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0]
  have hL := ct_product (d q 1) (fun n => P q a*c q a n) hr0
    (hd 1 one_ne_zero) (hb a ha hp)
  have hR := ct_product (d q a) (fun n => P q 1*c q 1 n) hr0
    (hd a ha) (hb 1 one_ne_zero hp1)
  have hI :
      (∮ z in C(0,r), ((∑' k : ℤ, d q 1 k*z^(-k))*
        (∑' n : ℤ, (P q a*c q a n)*z^n))*z⁻¹) =
      (∮ z in C(0,r), ((∑' k : ℤ, d q a k*z^(-k))*
        (∑' n : ℤ, (P q 1*c q 1 n)*z^n))*z⁻¹) := by
    apply circleIntegral.integral_congr hr0.le
    intro z hz
    have hzr : ‖z‖ = r := by simpa using hz
    have hz0 : z ≠ 0 := by
      intro h
      rw [h,norm_zero] at hzr
      exact hr0.ne' hzr.symm
    have hz1 : ‖z‖ < 1 := by rw [hzr]; exact hr1
    have hQz : ‖q^2/z‖ < 1 := by
      rw [norm_div,hzr,div_lt_one hr0]
      exact hqr
    simp only
    rw [d_series q 1 z hq hq0 one_ne_zero hz0,
      d_series q a z hq hq0 ha hz0,
      (scaled_kernel q a z hq hq0 ha hp hz0 hz1 hQz).tsum_eq,
      (scaled_kernel q 1 z hq hq0 one_ne_zero hp1 hz0 hz1 hQz).tsum_eq]
    simp only [one_mul]
    ring
  rw [hL,hR] at hI
  have hne : (2*Real.pi*Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero,Complex.I_ne_zero]
  exact mul_left_cancel₀ hne hI

private theorem d_one (q : ℂ) (n : ℤ) :
    d q 1 n = (-1:ℂ)^n*q^((n+1)^2) := by
  unfold d t
  have hs : (-1:ℂ)^(-1-n) = -(-1:ℂ)^n := by
    rw [show -1-n = -(n+1) by ring,zpow_neg,← inv_zpow,inv_neg,inv_one,
      zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),zpow_one]
    ring
  rw [hs,show (-1-n)^2=(n+1)^2 by ring]
  ring

/-- Entry 12.4.1: `entry_12_4_1` holds for all parameters. -/
theorem entry_12_4_1 (q a : ℂ) : RNotes.PartI.Chapter12.entry_12_4_1 q a := by
  unfold RNotes.PartI.Chapter12.entry_12_4_1
  rintro ⟨hq,hq0,ha,hp⟩
  change ‖q‖ < 1 at hq
  have hp1 := one_poles q hq hq0
  have hkey := diagonal_identity q a hq hq0 ha hp
  have hleft : (∑' n : ℤ, d q 1 n*(P q a*c q a n)) =
      P q a*(∑' n : ℤ, (-1:ℂ)^n*q^((n+1)^2)/(1-a*q^(2*n+1))) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [d_one,c,div_eq_mul_inv]
    ring
  have hright : (∑' n : ℤ, d q a n*(P q 1*c q 1 n)) =
      P q 1*(∑' n : ℤ, (-1:ℂ)^n*a^n*q^((n+1)^2)/(1-q^(2*n+1))) := by
    rw [← tsum_mul_left]
    calc
      _ = ∑' n : ℤ, d q a (-1-n)*(P q 1*c q 1 (-1-n)) :=
        ((Equiv.subLeft (-1:ℤ)).tsum_eq
          (fun n => d q a n*(P q 1*c q 1 n))).symm
      _ = _ := by
        apply tsum_congr
        intro n
        unfold d c t
        rw [show (-1:ℤ)-(-1-n)=n by ring,
          show (2:ℤ)*(-1-n)+1= -(2*n+1) by ring,zpow_neg,one_mul,
          show -a=(-1:ℂ)*a by ring,mul_zpow]
        have hx : q^(2*n+1) ≠ 0 := zpow_ne_zero _ hq0
        have hden : 1-q^(2*n+1) ≠ 0 := by
          simpa only [one_mul] using sub_ne_zero.mpr (Ne.symm (hp1 n))
        have hden' : 1-(q^(2*n+1))⁻¹ ≠ 0 := by
          have hh := sub_ne_zero.mpr (Ne.symm (hp1 (-1-n)))
          simpa only [one_mul,show (2:ℤ)*(-1-n)+1= -(2*n+1) by ring,
            zpow_neg] using hh
        have hexp : q^((n+1)^2) = q^(n^2)*q^(2*n+1) := by
          rw [← zpow_add₀ hq0]
          congr 1 <;> ring
        have hinv (x : ℂ) (hx' : x ≠ 0) (h1 : 1-x ≠ 0)
            (h2 : 1-x⁻¹ ≠ 0) :
            (1-x⁻¹)⁻¹ = (-x)/(1-x) := by
          calc
            (1-x⁻¹)⁻¹ = (1:ℂ)/(1-x⁻¹) := by simp only [one_div]
            _ = _ := by
              apply (div_eq_div_iff h2 h1).mpr
              field_simp [hx'] <;> ring
        rw [hexp, hinv _ hx hden hden'] <;> ring
  rw [hleft,hright] at hkey
  rw [phi_eq_P q hq hq0,theta_eq_P q a hq hq0 ha]
  have hPa := P_ne_zero q a hq hq0 ha hp
  have hP1 := P_ne_zero q 1 hq hq0 one_ne_zero hp1
  field_simp [hPa,hP1] <;> linear_combination hkey

end

end RNotes.PartI.Chapter12.Entry_12_4_1


