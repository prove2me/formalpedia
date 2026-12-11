-- Prove2me | Definitions.hex_4a.hex_ec.Def_RNotes_PartI_Chapter15_Entry_15_3_1
-- name    : RNotes_PartI_Chapter15_Entry_15_3_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T16:13:04.225645+00:00
-- url     : https://prove2.me/theorems/4aec0160-51de-5df9-8ba3-881baecf79a1
-- title:
--   Lost Notebook formalization support module PartI.Chapter15.Entry_15_3_1
-- statement:
--   Support module `RNotes.PartI.Chapter15.Entry_15_3_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 60 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter15.Entry_15_3_1 of the rnote repository at latest.

import Definitions.hex_88.hex_0f.Def_RNotes_PartI_Chapter15_Statements
import Definitions.hex_91.hex_13.Def_RNotes_Upstream_RogersRamanujan
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_be.hex_00.Def_RNotesQseries_Pending_Chapter20_Eisenstein
import Definitions.hex_26.hex_62.Def_RNotes_Foundation_RamanujanThetaE6
import Definitions.hex_5f.hex_14.Def_RNotesQseries_Chapter19_JacobiTripleSignChar
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part I, Entry 15.3.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 15.3.1.
The statement is the proposition `RNotes.PartI.Chapter15.entry_15_3_1` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter15.Entry_15_3_1


open RNotes RNotes.PartI.Chapter15
open Filter Set MeasureTheory
open scoped BigOperators Topology PowerSeries Interval
open RNotesQseries.Pending.Ch20Eisenstein
open RNotesQseries.Pending.Ch15FormalDeriv (thetaOp coeff_thetaOp)
open RNotesQseries.PartIV.Ch19
open RNotesQseries.PartIV.Ch20 (discriminantPS etaPS)
open RNotesQseries.PartI.Ch04Franklin (pentagonalSign)

noncomputable section

private abbrev PS := PowerSeries ℚ
private abbrev sig (k n : ℕ) : ℕ := ArithmeticFunction.sigma k n
private abbrev S (k : ℕ) : PS := divisorSigmaPS k
private abbrev P := eisensteinE2PS
private abbrev Q := eisensteinE4PS
private abbrev R := eisensteinE6PS

/-! ## Evaluation of rational formal series at a real nome. -/

private def term (A : PS) (t : ℝ) (n : ℕ) : ℝ :=
  (A.coeff n : ℝ) * t^n

private def ev (t : ℝ) (A : PS) : ℝ := ∑' n : ℕ, term A t n

private def Val (t : ℝ) (A : PS) (v : ℝ) : Prop :=
  HasSum (term A t) v

private theorem Val.eq {t : ℝ} {A : PS} {v : ℝ}
    (h : Val t A v) : ev t A = v := h.tsum_eq

private theorem val_C (t : ℝ) (c : ℚ) :
    Val t (PowerSeries.C c) (c : ℝ) := by
  unfold Val
  have he : term (PowerSeries.C c) t =
      fun n => if n=0 then (c:ℝ) else 0 := by
    funext n
    by_cases h : n=0 <;> simp [term, PowerSeries.coeff_C, h]
  rw [he]
  exact hasSum_ite_eq 0 _

private theorem val_one (t : ℝ) : Val t 1 1 := by
  simpa using val_C t 1

private theorem val_X (t : ℝ) : Val t (PowerSeries.X : PS) t := by
  unfold Val
  have he : term (PowerSeries.X : PS) t =
      fun n => if n=1 then t else 0 := by
    funext n
    by_cases h : n=1 <;> simp [term, PowerSeries.coeff_X, h]
  rw [he]
  exact hasSum_ite_eq 1 _

private theorem val_add {t : ℝ} {A B : PS} {a b : ℝ}
    (ha : Val t A a) (hb : Val t B b) : Val t (A+B) (a+b) := by
  unfold Val at *
  have he : term (A+B) t = (fun n : ℕ => term A t n + term B t n) := by
    funext n
    simp only [term, map_add, Rat.cast_add]
    ring
  rw [he]
  exact ha.add hb

private theorem val_sub {t : ℝ} {A B : PS} {a b : ℝ}
    (ha : Val t A a) (hb : Val t B b) : Val t (A-B) (a-b) := by
  unfold Val at *
  have he : term (A-B) t = (fun n : ℕ => term A t n - term B t n) := by
    funext n
    simp only [term, map_sub, Rat.cast_sub]
    ring
  rw [he]
  exact ha.sub hb

private theorem term_mul (A B : PS) (t : ℝ) (n : ℕ) :
    term (A*B) t n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, term A t ij.1 * term B t ij.2 := by
  unfold term
  rw [PowerSeries.coeff_mul]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, pow_add]
  ring

private theorem val_mul {t : ℝ} {A B : PS} {a b : ℝ}
    (ha : Val t A a) (hb : Val t B b) : Val t (A*B) (a*b) := by
  have hs : Summable (fun n : ℕ => ‖term (A*B) t n‖) := by
    apply (summable_norm_sum_mul_antidiagonal_of_summable_norm
      ha.summable.norm hb.summable.norm).congr
    intro n
    rw [term_mul]
  have he : ev t (A*B) = a*b := by
    unfold ev
    calc
      _ = ∑' n : ℕ, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          term A t ij.1 * term B t ij.2 := tsum_congr (term_mul A B t)
      _ = (∑' n : ℕ, term A t n)*(∑' n : ℕ, term B t n) :=
        (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
          ha.summable.norm hb.summable.norm).symm
      _ = _ := by rw [ha.tsum_eq,hb.tsum_eq]
  unfold Val
  rw [← he]
  exact hs.of_norm.hasSum

private theorem val_pow {t : ℝ} {A : PS} {a : ℝ}
    (ha : Val t A a) (k : ℕ) : Val t (A^k) (a^k) := by
  induction k with
  | zero => simpa only [pow_zero] using val_one t
  | succ k ih => simpa only [pow_succ] using val_mul ih ha

private theorem ev_C_mul (t : ℝ) (c : ℚ) (A : PS) :
    ev t (PowerSeries.C c*A) = (c:ℝ)*ev t A := by
  unfold ev
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [term, PowerSeries.coeff_C_mul, Rat.cast_mul, term]
  ring

/-! ## The divisor sum and its Lambert representation. -/

private theorem divisorSum_eq_sig (k n : ℕ) :
    Nat.divisorSum n (fun d => d^k) = sig k n := by
  change Nat.divisorSum n (fun d => d^k) = ArithmeticFunction.sigma k n
  classical
  by_cases hn : n=0
  · subst n
    simp [Nat.divisorSum, ArithmeticFunction.sigma_apply]
  have he : (Finset.Icc 1 n).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd⟩
      exact ⟨hd,hn⟩
    · rintro ⟨hd,_⟩
      have hm : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hd,hn⟩
      exact ⟨⟨Nat.pos_of_mem_divisors hm,
        Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩,hd⟩
  rw [Nat.divisorSum, ← Finset.sum_filter, he, ArithmeticFunction.sigma_apply]

private theorem sig_bound (k n : ℕ) : sig k n ≤ n^(k+1) := by
  change ArithmeticFunction.sigma k n ≤ n^(k+1)
  rw [ArithmeticFunction.sigma_apply]
  calc
    _ ≤ ∑ _d ∈ n.divisors, n^k := by
      apply Finset.sum_le_sum
      intro d hd
      exact Nat.pow_le_pow_left (Nat.le_of_dvd
        (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
        (Nat.dvd_of_mem_divisors hd)) k
    _ = n.divisors.card*n^k := by simp
    _ ≤ n*n^k := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)
    _ = _ := by rw [pow_succ']

private theorem coeff_S (k n : ℕ) :
    ((S k).coeff n : ℝ) = (sig k n : ℝ) := by
  rw [coeff_divisorSigmaPS, divisorSum_eq_sig]
  push_cast
  rfl

private theorem coeff_S_zero (k : ℕ) : (S k).coeff 0 = 0 :=
  coeff_zero_divisorSigmaPS k

private def lam (k : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (n+1:ℝ)^k*t^(n+1)/(1-t^(n+1))

private theorem real_disk {t : ℝ} (h : domain t) : ‖t‖ < 1 := by
  simpa [Real.norm_eq_abs, abs_of_pos h.1] using h.2

private theorem S_summable (k : ℕ) (t : ℝ) (h : domain t) :
    Summable (term (S k) t) := by
  have hg := summable_norm_pow_mul_geometric_of_norm_lt_one (k+1) (real_disk h)
  apply hg.of_norm_bounded
  intro n
  rw [term, coeff_S, norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast sig_bound k n) (norm_nonneg _)

private theorem S_pnat (k : ℕ) (t : ℝ) (h : domain t) :
    (∑' n : ℕ+, (sig k (n:ℕ):ℝ)*t^(n:ℕ)) = ev t (S k) := by
  have hs := S_summable k t h
  have he := tsum_zero_pnat_eq_tsum_nat hs
  have hz : term (S k) t 0 = 0 := by simp [term, coeff_S_zero, Nat.divisorSum]
  rw [hz,zero_add] at he
  unfold ev
  rw [← he]
  apply tsum_congr
  intro n
  rw [term,coeff_S]

private theorem val_S (k : ℕ) (t : ℝ) (h : domain t) :
    Val t (S k) (lam k t) := by
  have hs := S_summable k t h
  have he : lam k t = ev t (S k) := by
    unfold lam
    calc
      _ = ∑' n : ℕ+, (n:ℝ)^k*t^(n:ℕ)/(1-t^(n:ℕ)) := by
        symm
        simpa only [Nat.cast_add, Nat.cast_one] using
          (tsum_pnat_eq_tsum_succ
            (f := fun m : ℕ => (m:ℝ)^k*t^m/(1-t^m)))
      _ = ∑' n : ℕ+, (sig k (n:ℕ):ℝ)*t^(n:ℕ) :=
        tsum_pow_div_one_sub_eq_tsum_sigma (real_disk h) k
      _ = _ := S_pnat k t h
  unfold Val
  rw [he]
  exact hs.hasSum

private def pReal (t : ℝ) : ℝ := 1-24*lam 1 t

private theorem val_P (t : ℝ) (h : domain t) :
    Val t P (pReal t) := by
  change Val t (1-PowerSeries.C (24:ℚ)*S 1) (1-24*lam 1 t)
  simpa using val_sub (val_one t) (val_mul (val_C t 24) (val_S 1 t h))

private theorem val_Q (t : ℝ) (h : domain t) :
    Val t Q (eisensteinQ t) := by
  change Val t (1+PowerSeries.C (240:ℚ)*S 3) (1+240*lam 3 t)
  simpa using val_add (val_one t) (val_mul (val_C t 240) (val_S 3 t h))

private theorem val_R (t : ℝ) (h : domain t) :
    Val t R (eisensteinR t) := by
  change Val t (1-PowerSeries.C (504:ℚ)*S 5) (1-504*lam 5 t)
  simpa using val_sub (val_one t) (val_mul (val_C t 504) (val_S 5 t h))

private theorem Q_pos (t : ℝ) (h : domain t) : 0 < eisensteinQ t := by
  have hs : 0 ≤ ∑' n : ℕ, (n+1:ℝ)^3*t^(n+1)/(1-t^(n+1)) := by
    apply tsum_nonneg
    intro n
    have ht : t^(n+1) < 1 := pow_lt_one₀ h.1.le h.2 (by omega)
    exact div_nonneg (mul_nonneg (by positivity) (pow_nonneg h.1.le _))
      (sub_nonneg.mpr ht.le)
  unfold eisensteinQ
  linarith

/-! ## Justified differentiation of the power series. -/

private theorem shifted_geom (k : ℕ) (r : ℝ) (hr : domain r) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^k*r^n) := by
  have hs := (summable_pow_mul_geometric_of_norm_lt_one k (real_disk hr)).comp_injective
    (show Function.Injective (fun n : ℕ => n+1) from fun a b he => by
      change a+1=b+1 at he
      omega)
  apply (hs.mul_right r⁻¹).congr
  intro n
  change ((n+1:ℕ):ℝ)^k*r^(n+1)*r⁻¹ = ((n:ℝ)+1)^k*r^n
  push_cast
  rw [pow_succ r n]
  field_simp [hr.1.ne']

private theorem aff_bound (k n : ℕ) (c : ℚ) :
    ‖(((1+PowerSeries.C c*S k : PS).coeff n):ℝ)‖ ≤
      (1+‖(c:ℝ)‖)*((n:ℝ)+1)^(k+1) := by
  have hb : (sig k n:ℝ) ≤ ((n:ℝ)+1)^(k+1) := by
    calc
      _ ≤ (n:ℝ)^(k+1) := by exact_mod_cast sig_bound k n
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have h1 : 1 ≤ ((n:ℝ)+1)^(k+1) := one_le_pow₀ (by linarith)
  have hs : 0 ≤ (sig k n:ℝ) := Nat.cast_nonneg _
  rw [map_add,PowerSeries.coeff_C_mul,Rat.cast_add,Rat.cast_mul,coeff_S]
  calc
    _ ≤ ‖(((1:PS).coeff n):ℝ)‖+‖(c:ℝ)*(sig k n:ℝ)‖ := norm_add_le _ _
    _ ≤ 1+‖(c:ℝ)‖*((n:ℝ)+1)^(k+1) := by
      rw [norm_mul,Real.norm_of_nonneg hs]
      apply add_le_add
      · by_cases hn : n=0 <;> simp [PowerSeries.coeff_one,hn]
      · exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ ≤ _ := by nlinarith only [h1]

private theorem Q_bound (n : ℕ) :
    ‖(Q.coeff n:ℝ)‖ ≤ (1+‖(240:ℝ)‖)*((n:ℝ)+1)^4 := by
  simpa [eisensteinE4PS] using aff_bound 3 n (240:ℚ)

private theorem R_bound (n : ℕ) :
    ‖(R.coeff n:ℝ)‖ ≤ (1+‖(-504:ℝ)‖)*((n:ℝ)+1)^6 := by
  have he : R = 1+PowerSeries.C (-504:ℚ)*S 5 := by
    change eisensteinE6PS = 1+PowerSeries.C (-504:ℚ)*S 5
    unfold eisensteinE6PS
    rw [map_neg]
    ring
  rw [he]
  simpa using aff_bound 5 n (-504:ℚ)

private theorem hasDerivAt_ev (A : PS) (C : ℝ) (k : ℕ)
    (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖(A.coeff n:ℝ)‖ ≤ C*((n:ℝ)+1)^k)
    (t : ℝ) (ht : domain t) (hs : Summable (term A t)) :
    HasDerivAt (fun x : ℝ => ev x A) (ev t (thetaOp A)/t) t := by
  obtain ⟨r,htr,hr1⟩ := exists_between ht.2
  have hr : domain r := ⟨ht.1.trans htr,hr1⟩
  let g : ℕ → ℝ → ℝ := fun n x => term A x n
  let g' : ℕ → ℝ → ℝ := fun n x => (A.coeff n:ℝ)*((n:ℝ)*x^(n-1))
  let u : ℕ → ℝ := fun n => C*((n:ℝ)+1)^(k+1)*r^n/r
  have hu : Summable u := by
    simpa [u,div_eq_mul_inv,mul_assoc] using
      (((shifted_geom (k+1) r hr).mul_left C).mul_right r⁻¹)
  have hg (n : ℕ) (x : ℝ) (hx : x ∈ Ioo 0 r) :
      HasDerivAt (g n) (g' n x) x := by
    simpa [g,g',term] using (hasDerivAt_pow n x).const_mul (A.coeff n:ℝ)
  have hg' (n : ℕ) (x : ℝ) (hx : x ∈ Ioo 0 r) : ‖g' n x‖ ≤ u n := by
    have hrpos : 0 < r := hr.1
    have hxpos : 0 < x := hx.1
    by_cases hn : n=0
    · subst n
      simp only [g',Nat.cast_zero,zero_mul,mul_zero,norm_zero]
      simpa only [u, Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one] using
        (div_nonneg hC hrpos.le : 0 ≤ C/r)
    have hp : x^(n-1) ≤ r^(n-1) := pow_le_pow_left₀ hx.1.le hx.2.le _
    have hnr : (n:ℝ) ≤ (n:ℝ)+1 := by linarith
    have hpow : r^(n-1) = r^n/r := by
      have he : n-1+1=n := by omega
      apply (eq_div_iff hr.1.ne').2
      rw [← pow_succ,he]
    calc
      _ = ‖(A.coeff n:ℝ)‖*((n:ℝ)*x^(n-1)) := by
        unfold g'
        rw [norm_mul, Real.norm_of_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1.le _))]
      _ ≤ (C*((n:ℝ)+1)^k)*(((n:ℝ)+1)*r^(n-1)) :=
        mul_le_mul (hb n)
          (mul_le_mul hnr hp (pow_nonneg hx.1.le _) (by positivity))
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1.le _))
          (mul_nonneg hC (pow_nonneg (by positivity) _))
      _ = u n := by
        dsimp only [u]
        rw [hpow,pow_succ]
        ring
  have htmem : t ∈ Ioo (0:ℝ) r := ⟨ht.1,htr⟩
  have hd := hasDerivAt_tsum_of_isPreconnected (u := u)
    (g := g) (g' := g') (y₀ := t)
    hu isOpen_Ioo (convex_Ioo (0:ℝ) r).isPreconnected hg hg' htmem hs htmem
  have he : t*(∑' n : ℕ, g' n t) = ev t (thetaOp A) := by
    unfold ev
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold g' term
    rw [coeff_thetaOp,Rat.cast_mul]
    push_cast
    by_cases hn : n=0
    · subst n
      simp
    · have hn' : n-1+1=n := by omega
      calc
        _ = (A.coeff n:ℝ)*(n:ℝ)*(t^(n-1)*t) := by ring
        _ = _ := by rw [← pow_succ,hn']
  have hdval : (∑' n : ℕ, g' n t) = ev t (thetaOp A)/t :=
    (eq_div_iff ht.1.ne').2 (by simpa [mul_comm] using he)
  rw [hdval] at hd
  exact hd

private theorem Q_hasDerivAt (t : ℝ) (h : domain t) :
    HasDerivAt eisensteinQ ((pReal t*eisensteinQ t-eisensteinR t)/(3*t)) t := by
  have hp := val_P t h
  have hq := val_Q t h
  have hr := val_R t h
  have hid : (3:PS)*thetaOp Q=P*Q-R := RamanujanThetaE4_all
  have he := congrArg (ev t) hid
  change ev t (PowerSeries.C (3:ℚ)*thetaOp Q)=ev t (P*Q-R) at he
  rw [ev_C_mul,(val_sub (val_mul hp hq) hr).eq] at he
  norm_num at he
  have htheta : ev t (thetaOp Q) = (pReal t*eisensteinQ t-eisensteinR t)/3 := by
    linarith
  have hd := hasDerivAt_ev Q (1+‖(240:ℝ)‖) 4 (by positivity) Q_bound t h hq.summable
  rw [htheta] at hd
  have hh : (pReal t*eisensteinQ t-eisensteinR t)/3/t =
      (pReal t*eisensteinQ t-eisensteinR t)/(3*t) := by ring
  rw [hh] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (0:ℝ) 1 from h)] with x hx
  exact (val_Q x hx).eq.symm

private theorem R_hasDerivAt (t : ℝ) (h : domain t) :
    HasDerivAt eisensteinR ((pReal t*eisensteinR t-eisensteinQ t^2)/(2*t)) t := by
  have hp := val_P t h
  have hq := val_Q t h
  have hr := val_R t h
  have hid : (2:PS)*thetaOp R=P*R-Q^2 := RNotes.Foundation.RamanujanThetaE6.ramanujanThetaE6
  have he := congrArg (ev t) hid
  change ev t (PowerSeries.C (2:ℚ)*thetaOp R)=ev t (P*R-Q^2) at he
  rw [ev_C_mul,(val_sub (val_mul hp hr) (val_pow hq 2)).eq] at he
  norm_num at he
  have htheta : ev t (thetaOp R) = (pReal t*eisensteinR t-eisensteinQ t^2)/2 := by
    linarith
  have hd := hasDerivAt_ev R (1+‖(-504:ℝ)‖) 6 (by positivity) R_bound t h hr.summable
  rw [htheta] at hd
  have hh : (pReal t*eisensteinR t-eisensteinQ t^2)/2/t =
      (pReal t*eisensteinR t-eisensteinQ t^2)/(2*t) := by ring
  rw [hh] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (0:ℝ) 1 from h)] with x hx
  exact (val_R x hx).eq.symm

/-! ## Strictly positive discriminant. -/

private theorem val_euler (t : ℝ) (h : domain t) :
    Val t (qPochInfPS ℚ) (f t) := by
  have hn : ‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real] using real_disk h
  have hs : Summable (fun n : ℕ => (qPochInfPS ℂ).coeff n*(t:ℂ)^n) := by
    apply (summable_norm_pentagonalSign_mul_pow (t:ℂ) hn).of_norm.congr
    intro n
    rw [coeff_qPochInfPS_eq_pentagonalSign]
  have he := eulerPentagonalInfiniteProduct_eq_tsum_qPochInfPS_coeff (t:ℂ) hn
  rw [RNotes.Upstream.eulerPentagonalInfiniteProduct_eq_qPochhammer] at he
  have hc : HasSum (fun n : ℕ => (qPochInfPS ℂ).coeff n*(t:ℂ)^n)
      (qPochhammerInfinity (t:ℂ) (t:ℂ)) := by
    rw [he]
    exact hs.hasSum
  have hr := Complex.reCLM.hasSum hc
  change HasSum (fun n : ℕ => ((qPochInfPS ℂ).coeff n*(t:ℂ)^n).re) (f t) at hr
  unfold Val
  have hterms : term (qPochInfPS ℚ) t =
      (fun n : ℕ => ((qPochInfPS ℂ).coeff n*(t:ℂ)^n).re) := by
    funext n
    rw [term, coeff_qPochInfPS_eq_pentagonalSign ℚ n,
      coeff_qPochInfPS_eq_pentagonalSign ℂ n]
    push_cast <;> simp only [← Complex.ofReal_pow, ← Complex.ofReal_intCast,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hterms]
  exact hr

private theorem f_pos (t : ℝ) (h : domain t) : 0 < f t := by
  have hc := RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast t t
    (by simpa [abs_of_pos h.1] using h.2)
  unfold f
  rw [← hc,Complex.ofReal_re]
  exact RNotes.PartI.Chapter02.qPochR_pos t t
    (by simpa [abs_of_pos h.1] using h.2)
    (by simpa [abs_of_pos h.1] using h.2)

private theorem discriminant (t : ℝ) (h : domain t) :
    eisensteinQ t^3-eisensteinR t^2=1728*t*f t^24 := by
  have hid := eisensteinE4_cubed_sub_eisensteinE6_squared_eq_1728_discriminantPS
    RamanujanThetaE4_all RNotes.Foundation.RamanujanThetaE6.ramanujanThetaE6
  have hleft := val_sub (val_pow (val_Q t h) 3) (val_pow (val_R t h) 2)
  have hright := val_mul (val_C t 1728)
    (val_mul (val_X t) (val_pow (val_euler t h) 24))
  have he := congrArg (ev t) hid
  unfold discriminantPS etaPS at he
  rw [hleft.eq,hright.eq] at he
  norm_num at he
  linarith only [he]

private def A (t : ℝ) : ℝ := Real.rpow (eisensteinQ t) (3/2)

private theorem A_eq (t : ℝ) (h : domain t) :
    A t = eisensteinQ t * Real.sqrt (eisensteinQ t) := by
  change eisensteinQ t ^ (3/2:ℝ) = eisensteinQ t * Real.sqrt (eisensteinQ t)
  rw [Real.sqrt_eq_rpow, show (3/2:ℝ)=1+1/2 by norm_num,
    Real.rpow_add (Q_pos t h),Real.rpow_one]

private theorem A_sq (t : ℝ) (h : domain t) :
    A t^2=eisensteinQ t^3 := by
  rw [A_eq t h,mul_pow,Real.sq_sqrt (Q_pos t h).le]
  ring

private theorem A_pm_pos (t : ℝ) (h : domain t) :
    0 < A t-eisensteinR t ∧ 0 < A t+eisensteinR t := by
  have ha : 0 < A t := Real.rpow_pos_of_pos (Q_pos t h) _
  have hd : 0 < A t^2-eisensteinR t^2 := by
    rw [A_sq t h,discriminant t h]
    exact mul_pos (mul_pos (by norm_num) h.1) (pow_pos (f_pos t h) _)
  have hab : eisensteinR t^2 < A t^2 := by linarith
  have hlt : |eisensteinR t| < A t := by
    by_contra! hh
    have hh' := pow_le_pow_left₀ ha.le hh 2
    rw [sq_abs] at hh'
    linarith
  have hh := abs_lt.mp hlt
  constructor <;> linarith

/-! ## Primitive and derivative. -/

private def primitive (t : ℝ) : ℝ :=
  Real.log (A t-eisensteinR t)-Real.log (A t+eisensteinR t)

private theorem primitive_eq (t : ℝ) (h : domain t) :
    primitive t = Real.log ((A t-eisensteinR t)/(A t+eisensteinR t)) := by
  obtain ⟨hm,hp⟩ := A_pm_pos t h
  exact (Real.log_div hm.ne' hp.ne').symm

private theorem A_hasDerivAt (t : ℝ) (h : domain t) :
    HasDerivAt A
      (Real.sqrt (eisensteinQ t)*(pReal t*eisensteinQ t-eisensteinR t)/(2*t)) t := by
  have hq := Q_hasDerivAt t h
  have hp := Q_pos t h
  have hd := (Real.hasDerivAt_rpow_const (x := eisensteinQ t) (p := (3:ℝ)/2)
    (Or.inl hp.ne')).comp t hq
  have he : (3/2:ℝ)*(eisensteinQ t)^(3/2-1:ℝ)*
        ((pReal t*eisensteinQ t-eisensteinR t)/(3*t)) =
        Real.sqrt (eisensteinQ t)*(pReal t*eisensteinQ t-eisensteinR t)/(2*t) := by
    rw [show (3/2-1:ℝ)=1/2 by norm_num, ← Real.sqrt_eq_rpow]
    ring
  rw [he] at hd
  exact hd

private theorem primitive_hasDerivAt (t : ℝ) (h : domain t) :
    HasDerivAt primitive (Real.sqrt (eisensteinQ t)/t) t := by
  let x := eisensteinQ t
  let y := eisensteinR t
  let z := Real.sqrt x
  let p := pReal t
  let a := A t
  let da := z*(p*x-y)/(2*t)
  let dy := (p*y-x^2)/(2*t)
  have ht0 := h.1.ne'
  have ha : HasDerivAt A da t := A_hasDerivAt t h
  have hy : HasDerivAt eisensteinR dy t := R_hasDerivAt t h
  obtain ⟨hm,hp⟩ := A_pm_pos t h
  have hm' : a-y ≠ 0 := hm.ne'
  have hp' : a+y ≠ 0 := hp.ne'
  have hz : z^2=x := Real.sq_sqrt (Q_pos t h).le
  have hax : a=x*z := A_eq t h
  have hsq : a^2=x^3 := A_sq t h
  have hD : a^2-y^2 ≠ 0 := by
    rw [show a^2-y^2=(a-y)*(a+y) by ring]
    exact mul_ne_zero hm' hp'
  have hd1 := (Real.hasDerivAt_log hm.ne').comp t (ha.sub hy)
  have hd2 := (Real.hasDerivAt_log hp.ne').comp t (ha.add hy)
  have hd := hd1.sub hd2
  have he : (a-y)⁻¹*(da-dy)-(a+y)⁻¹*(da+dy)=z/t := by
    calc
      _ = 2*(da*y-dy*a)/(a^2-y^2) := by
        field_simp [hm',hp',hD] <;> ring
      _ = (z*(x^3-y^2)/t)/(a^2-y^2) := by
        congr 1
        dsimp only [da,dy]
        rw [hax]
        field_simp [ht0] <;> ring
      _ = _ := by
        rw [← hsq]
        field_simp [ht0,hD]
  change HasDerivAt primitive
    ((a-y)⁻¹*(da-dy)-(a+y)⁻¹*(da+dy)) t at hd
  rw [he] at hd
  exact hd

/-! ## The normalization at the square lattice. -/

private def t0 : ℝ := Real.exp (-2*Real.pi)

private theorem t0_domain : domain t0 := by
  constructor
  · exact Real.exp_pos _
  · unfold t0
    exact Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])

private theorem B6 : bernoulli 6 = 1/42 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  rw [bernoulli,bernoulli'_def]
  norm_num [Finset.sum_range_succ,h5]
  <;> norm_num [show Nat.choose 6 2 = 15 by decide,
    show Nat.choose 6 4 = 15 by decide]

private theorem E6_I_zero :
    ModularForm.E (k := 6) (by decide) UpperHalfPlane.I = 0 := by
  let g := ModularForm.E (k := 6) (by decide)
  have hfix : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_S_smul]
    change (-Complex.I)⁻¹ = Complex.I
    field_simp [Complex.I_ne_zero]
    exact Complex.I_sq.symm
  have htrans : g (ModularGroup.S • UpperHalfPlane.I) =
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.S))
          (UpperHalfPlane.I : ℂ) ^ ((6 : ℕ) : ℤ) * g UpperHalfPlane.I :=
    SlashInvariantForm.slash_action_eqn'' g
      (MonoidHom.mem_range.mpr ⟨ModularGroup.S, rfl⟩) UpperHalfPlane.I
  rw [hfix,ModularGroup.denom_S,UpperHalfPlane.coe_I] at htrans
  have hI6 : Complex.I^(6:ℤ) = -1 := by
    rw [show (6:ℤ)=((6:ℕ):ℤ) by norm_num,zpow_natCast,
      show (6:ℕ)=2*3 by decide,pow_mul,Complex.I_sq]
    norm_num
  change g UpperHalfPlane.I = Complex.I^(6:ℤ)*g UpperHalfPlane.I at htrans
  rw [hI6] at htrans
  change g UpperHalfPlane.I = 0
  linear_combination htrans/2

private theorem nome_I :
    Complex.exp (2*(Real.pi:ℂ)*Complex.I*(UpperHalfPlane.I:ℂ)) = (t0:ℂ) := by
  rw [UpperHalfPlane.coe_I]
  have he : 2*(Real.pi:ℂ)*Complex.I*Complex.I = ((-2*Real.pi:ℝ):ℂ) := by
    calc
      _ = (2*(Real.pi:ℂ))*Complex.I^2 := by ring
      _ = _ := by rw [Complex.I_sq]; push_cast; ring
  rw [he,← Complex.ofReal_exp]
  rfl

private theorem R_t0_zero : eisensteinR t0=0 := by
  have h := t0_domain
  let a : ℕ+ → ℝ := fun n => (sig 5 (n:ℕ):ℝ)*t0^(n:ℕ)
  have hs : Summable a := by
    have hh := (S_summable 5 t0 h).comp_injective
      (show Function.Injective (fun n : ℕ+ => (n:ℕ)) from PNat.coe_injective)
    apply hh.congr
    intro n
    change term (S 5) t0 (n:ℕ) = (sig 5 (n:ℕ):ℝ)*t0^(n:ℕ)
    rw [term,coeff_S]
  have hsum : (∑' n : ℕ+, a n)=lam 5 t0 := by
    unfold a
    exact (S_pnat 5 t0 h).trans (val_S 5 t0 h).eq
  have hcast : (∑' n : ℕ+, (a n:ℂ)) = (lam 5 t0:ℂ) := by
    have hh : HasSum a (lam 5 t0) := by rw [← hsum]; exact hs.hasSum
    exact (Complex.ofRealCLM.hasSum hh).tsum_eq
  have hq := EisensteinSeries.q_expansion_bernoulli (k := 6)
    (by decide) (by decide) UpperHalfPlane.I
  rw [E6_I_zero,nome_I,B6] at hq
  have he : (∑' n : ℕ+, (sig 5 (n:ℕ):ℂ)*(t0:ℂ)^(n:ℤ)) =
      ∑' n : ℕ+, (a n:ℂ) := by
    apply tsum_congr
    intro n
    change (sig 5 (n:ℕ):ℂ)*(t0:ℂ)^((n:ℕ):ℤ) = _
    rw [zpow_natCast]
    unfold a
    push_cast
    rfl
  norm_num at hq
  -- Normalize the exponent 6-1 and the Bernoulli coefficient,
  -- without evaluating any infinite sum.
  change (0:ℂ)=1-504*(∑' n : ℕ+, (sig 5 (n:ℕ):ℂ)*(t0:ℂ)^(n:ℤ)) at hq
  rw [he,hcast] at hq
  have hr : (0:ℝ)=1-504*lam 5 t0 := by exact_mod_cast hq
  unfold eisensteinR lam at *
  exact hr.symm

private theorem primitive_t0 : primitive t0=0 := by
  unfold primitive
  rw [R_t0_zero,sub_zero,add_zero,sub_self]

/-! ## Fundamental theorem of calculus. -/

/-- Entry 15.3.1: `entry_15_3_1` holds for all parameters. -/
theorem entry_15_3_1 (q : ℝ) : RNotes.PartI.Chapter15.entry_15_3_1 q := by
  unfold RNotes.PartI.Chapter15.entry_15_3_1
  intro hq
  change (∫ t in t0..q, Real.sqrt (eisensteinQ t)/t) =
    Real.log ((A q-eisensteinR q)/(A q+eisensteinR q))
  have hd (t : ℝ) (ht : t ∈ uIcc t0 q) : domain t := by
    change min t0 q ≤ t ∧ t ≤ max t0 q at ht
    exact ⟨(lt_min t0_domain.1 hq.1).trans_le ht.1,
      ht.2.trans_lt (max_lt t0_domain.2 hq.2)⟩
  have hc : ContinuousOn (fun t : ℝ => Real.sqrt (eisensteinQ t)/t)
      (uIcc t0 q) := by
    intro t ht
    have hh := hd t ht
    have hQ := (Q_hasDerivAt t hh).continuousAt
    exact ((Real.continuous_sqrt.continuousAt.comp hQ).div continuousAt_id
      hh.1.ne').continuousWithinAt
  have hi : IntervalIntegrable (fun t : ℝ => Real.sqrt (eisensteinQ t)/t)
      volume t0 q := hc.intervalIntegrable
  have hderiv (t : ℝ) (ht : t ∈ uIcc t0 q) :
      HasDerivAt primitive (Real.sqrt (eisensteinQ t)/t) t :=
    primitive_hasDerivAt t (hd t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi,
    primitive_t0,sub_zero,primitive_eq q hq]

/-- The integrability certificate used in Entry 15.3.1, stated independently
of the value of the interval integral. Both endpoint orders are allowed. -/
theorem integrable_sqrt_Q_div (q : ℝ) (hq : domain q) :
    IntervalIntegrable (fun t : ℝ => Real.sqrt (eisensteinQ t) / t)
      volume (Real.exp (-2 * Real.pi)) q := by
  change IntervalIntegrable (fun t : ℝ => Real.sqrt (eisensteinQ t) / t)
    volume t0 q
  have hd (t : ℝ) (ht : t ∈ uIcc t0 q) : domain t := by
    change min t0 q ≤ t ∧ t ≤ max t0 q at ht
    exact ⟨(lt_min t0_domain.1 hq.1).trans_le ht.1,
      ht.2.trans_lt (max_lt t0_domain.2 hq.2)⟩
  have hc : ContinuousOn (fun t : ℝ => Real.sqrt (eisensteinQ t) / t)
      (uIcc t0 q) := by
    intro t ht
    have hh := hd t ht
    have hQ := (Q_hasDerivAt t hh).continuousAt
    exact ((Real.continuous_sqrt.continuousAt.comp hQ).div continuousAt_id
      hh.1.ne').continuousWithinAt
  exact hc.intervalIntegrable

end

end RNotes.PartI.Chapter15.Entry_15_3_1


