-- Prove2me | solution 1 for Erdos4.erdos_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T21:31:41.103668+00:00
-- url     : https://prove2.me/submissions/9ffebb41-349e-4c77-b77a-d6900bf97e51
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_d6.hex_7b.Def_Erdos4Core
import Theorems.hex_b7.hex_f3.Thm_Erdos4Analytic_indexed_pnt
import Theorems.hex_0c.hex_04.Thm_Erdos4Analytic_maynard_limsup


/-!
# Initial, fully proved prime-index facts for Erdős Problem 4
-/

namespace Erdos4

open Real

/-- Every index in the prime enumeration is prime. -/
theorem nth_prime_is_prime (n : ℕ) : (n.nth Nat.Prime).Prime := by
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

/-- Consecutive enumerated primes strictly increase. -/
theorem nth_prime_succ_lt (n : ℕ) :
    n.nth Nat.Prime < (n + 1).nth Nat.Prime := by
  exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (Nat.lt_succ_self n)

/-- The natural-number prime gap is positive. -/
theorem prime_gap_pos (n : ℕ) : 0 < primeGap n := by
  unfold primeGap
  exact Nat.sub_pos_of_lt (nth_prime_succ_lt n)

/-- The usual real-number comparison between consecutive primes. -/
theorem nth_prime_succ_lt_real (n : ℕ) :
    (n.nth Nat.Prime : ℝ) < (n + 1).nth Nat.Prime := by
  exact_mod_cast nth_prime_succ_lt n

/-- The same positive gap after the usual real-number coercion. -/
theorem prime_gap_pos_real (n : ℕ) :
    (0 : ℝ) < ((n + 1).nth Nat.Prime - n.nth Nat.Prime : ℝ) := by
  have h : (n.nth Nat.Prime : ℝ) < (n + 1).nth Nat.Prime := nth_prime_succ_lt_real n
  linarith

end Erdos4


/-!
# Iterated logarithms occurring in Erdős Problem 4

The logarithms in the target are real logarithms, not natural-number logarithms.
This file isolates a convenient, sufficiently large domain on which every factor
in the target's scale is positive. It proves no prime-gap estimate.
-/

namespace Erdos4

open Real

/-- Above $\exp(\exp(\exp 1))$, all logarithms needed by the target are regular. -/
theorem scaleRegular_of_large {x : ℝ}
    (hx : exp (exp (exp 1)) < x) : ScaleRegular x := by
  have h₁ : exp (exp 1) < log x := by
    simpa only [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos (Real.exp (Real.exp 1))) hx
  have h₂ : exp 1 < log (log x) := by
    simpa only [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos (Real.exp 1)) h₁
  have h₃ : 1 < log (log (log x)) := by
    simpa only [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) h₂
  exact ⟨(Real.exp_pos (Real.exp (Real.exp 1))).trans hx, h₁, h₂, h₃⟩

namespace ScaleRegular

/-- The first logarithm is positive on the regularity domain. -/
theorem log_pos {x : ℝ} (hx : ScaleRegular x) : 0 < log x :=
  (Real.exp_pos (Real.exp 1)).trans hx.log_gt

/-- The second logarithm is positive on the regularity domain. -/
theorem log_log_pos {x : ℝ} (hx : ScaleRegular x) : 0 < log (log x) :=
  (Real.exp_pos 1).trans hx.log_log_gt

/-- The third logarithm is positive on the regularity domain. -/
theorem log_log_log_pos {x : ℝ} (hx : ScaleRegular x) : 0 < log (log (log x)) :=
  zero_lt_one.trans hx.log_log_log_gt_one

/-- The fourth logarithm is positive on the regularity domain. -/
theorem log_log_log_log_pos {x : ℝ} (hx : ScaleRegular x) :
    0 < log (log (log (log x))) :=
  Real.log_pos hx.log_log_log_gt_one

/-- Regularity makes the denominator of the large-gap scale strictly positive. -/
theorem log_log_log_sq_pos {x : ℝ} (hx : ScaleRegular x) :
    0 < log (log (log x)) ^ 2 :=
  sq_pos_of_pos hx.log_log_log_pos

/-- Regularity makes the complete scale strictly positive. -/
theorem largeGapScale_pos {x : ℝ} (hx : ScaleRegular x) : 0 < largeGapScale x := by
  unfold largeGapScale
  have h₁ := hx.log_pos
  have h₂ := hx.log_log_pos
  have h₃ := hx.log_log_log_sq_pos
  have h₄ := hx.log_log_log_log_pos
  positivity

/-- The explicit regularity domain is upward closed. -/
theorem mono {x y : ℝ} (hx : ScaleRegular x) (hxy : x ≤ y) : ScaleRegular y := by
  have hlog : 0 < log x := hx.log_pos
  have hloglog : 0 < log (log x) := hx.log_log_pos
  have h₁ : log x ≤ log y := Real.log_le_log hx.positive hxy
  have h₂ : log (log x) ≤ log (log y) := Real.log_le_log hlog h₁
  have h₃ : log (log (log x)) ≤ log (log (log y)) := Real.log_le_log hloglog h₂
  exact ⟨hx.positive.trans_le hxy, hx.log_gt.trans_le h₁,
    hx.log_log_gt.trans_le h₂, hx.log_log_log_gt_one.trans_le h₃⟩

end ScaleRegular

/-- The natural-number version of the sufficient regularity cutoff. -/
theorem scaleRegular_nat_of_large {n : ℕ}
    (hn : exp (exp (exp 1)) < (n : ℝ)) : ScaleRegular (n : ℝ) :=
  scaleRegular_of_large hn

/-- Casting the natural-number gap agrees with the real subtraction in the
formal target, because consecutive primes strictly increase. -/
theorem primeGap_cast (n : ℕ) :
    (primeGap n : ℝ) =
      ((n + 1).nth Nat.Prime : ℝ) - (n.nth Nat.Prime : ℝ) := by
  exact Nat.cast_sub (nth_prime_succ_lt n).le

/-- `largeGapScale` is exactly the real expression used by `Erdos4For`.
This uses `primeGap_cast`; it is a statement-correspondence check, not an
analytic estimate. -/
theorem erdos4For_iff_largeGapScale (C : ℝ) :
    Erdos4For C ↔
      {n : ℕ | (primeGap n : ℝ) > C * largeGapScale (n : ℝ)}.Infinite := by
  unfold Erdos4For
  simp only [largeGapScale, ← primeGap_cast, div_eq_mul_inv, mul_assoc]

end Erdos4


/-!
# The asymptotic and indexing bridge for Erdős Problem 4

This file proves the lossless passage from Maynard's normalization at the
prime `p_n` to the frozen target's normalization at the index `n`.  The deep
prime-gap estimate is an explicit hypothesis, not a theorem asserted here.
-/

namespace Erdos4

open Filter Asymptotics Topology Real

/-- Asymptotic equivalence of first logarithms propagates through all four
iterated logarithms and through the complete large-gap scale. -/
theorem largeGapScale_isEquivalent_of_log {ι : Type*} {l : Filter ι}
    {f g : ι → ℝ} (hg : Tendsto g l atTop)
    (hfg : (fun x => log (f x)) ~[l] (fun x => log (g x))) :
    (fun x => largeGapScale (f x)) ~[l] (fun x => largeGapScale (g x)) := by
  have hg₁ : Tendsto (fun x => log (g x)) l atTop := Real.tendsto_log_atTop.comp hg
  have hg₂ : Tendsto (fun x => log (log (g x))) l atTop :=
    Real.tendsto_log_atTop.comp hg₁
  have hg₃ : Tendsto (fun x => log (log (log (g x)))) l atTop :=
    Real.tendsto_log_atTop.comp hg₂
  have h₂ := hfg.log hg₁
  have h₃ := h₂.log hg₂
  have h₄ := h₃.log hg₃
  exact ((h₂.mul h₄).div (h₃.pow 2)).mul hfg

/-- Specialization to Maynard's scale versus the index scale. -/
theorem maynardScale_isEquivalent_largeGapScale
    (hlog : nthPrimeLog ~[atTop] (fun n : ℕ => log (n : ℝ))) :
    maynardScale ~[atTop] (fun n : ℕ => largeGapScale (n : ℝ)) := by
  apply largeGapScale_isEquivalent_of_log tendsto_natCast_atTop_atTop
  exact hlog

/-- The standard indexed prime-number-theorem equivalence implies precisely
the logarithmic equivalence needed by the scale bridge. -/
theorem nthPrimeLog_isEquivalent_log_of_prime_isEquivalent
    (hprime : (fun n : ℕ => (n.nth Nat.Prime : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) * log (n : ℝ))) :
    nthPrimeLog ~[atTop] (fun n : ℕ => log (n : ℝ)) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlogn : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hn
  have hprod : Tendsto (fun n : ℕ => (n : ℝ) * log (n : ℝ)) atTop atTop :=
    hn.atTop_mul_atTop₀ hlogn
  have hlittle : (fun n : ℕ => log (log (n : ℝ))) =o[atTop]
      (fun n : ℕ => log (n : ℝ)) := by
    simpa only [Function.comp_def, id_eq] using
      Real.isLittleO_log_id_atTop.comp_tendsto hlogn
  have hprodlog : (fun n : ℕ => log ((n : ℝ) * log (n : ℝ))) ~[atTop]
      (fun n : ℕ => log (n : ℝ)) := by
    apply (Asymptotics.IsEquivalent.refl.add_isLittleO hlittle).congr_left
    filter_upwards [hn.eventually_gt_atTop 0, hlogn.eventually_gt_atTop 0] with n hn' hlogn'
    exact (Real.log_mul hn'.ne' hlogn'.ne').symm
  exact (hprime.log hprod).trans hprodlog

/-- For a real sequence, testing every positive real level frequently is
exactly the extended-real limsup being infinite. -/
theorem frequently_pos_iff_erreal_limsup_eq_top (u : ℕ → ℝ) :
    (∀ C : ℝ, 0 < C → ∃ᶠ n in atTop, C < u n) ↔
      limsup (fun n => (u n : EReal)) atTop = ⊤ := by
  constructor
  · intro h
    rw [EReal.eq_top_iff_forall_lt]
    intro C
    let D : ℝ := max C 0 + 1
    have hD : 0 < D := by dsimp [D]; positivity
    have hCD : C < D := by
      exact (le_max_left C 0).trans_lt (lt_add_one (max C 0))
    have hlim : (D : EReal) ≤ limsup (fun n => (u n : EReal)) atTop := by
      apply le_limsup_of_frequently_le'
      exact (h D hD).mono fun n hn => (EReal.coe_lt_coe_iff.mpr hn).le
    exact (EReal.coe_lt_coe_iff.mpr hCD).trans_le hlim
  · intro h C hC
    have hlt : (C : EReal) < limsup (fun n => (u n : EReal)) atTop := by
      rw [h]
      exact EReal.coe_lt_top C
    exact (frequently_lt_of_lt_limsup (h := hlt)).mono fun n hn => EReal.coe_lt_coe_iff.mp hn

/-- The ratio predicate is literally Maynard's infinite extended-real
limsup statement. -/
theorem maynardRatioUnbounded_iff_erreal_limsup :
    MaynardRatioUnbounded ↔
      limsup (fun n => (normalizedMaynardGap n : EReal)) atTop = ⊤ :=
  frequently_pos_iff_erreal_limsup_eq_top normalizedMaynardGap

/-- The enumerated primes tend to infinity as natural numbers. -/
theorem tendsto_nthPrime_atTop : Tendsto (fun n : ℕ => n.nth Nat.Prime) atTop atTop :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop

/-- The real-coerced enumerated primes tend to infinity. -/
theorem tendsto_nthPrime_real_atTop :
    Tendsto (fun n : ℕ => (n.nth Nat.Prime : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_nthPrime_atTop

/-- Maynard's scale is eventually strictly positive at the enumerated primes. -/
theorem eventually_maynardScale_pos : ∀ᶠ n in atTop, 0 < maynardScale n := by
  filter_upwards [tendsto_nthPrime_real_atTop.eventually_gt_atTop
    (exp (exp (exp 1)))] with n hn
  exact (scaleRegular_of_large hn).largeGapScale_pos

/-- The usual ratio formulation of an unbounded normalized limsup implies the
multiplicative formulation used in the lossless transfer. -/
theorem maynardUnbounded_of_ratioUnbounded
    (hgap : MaynardRatioUnbounded) : MaynardUnbounded := by
  intro C hC
  exact ((hgap C hC).and_eventually eventually_maynardScale_pos).mono fun n hn =>
    (lt_div_iff₀ hn.2).mp hn.1

/-- The frequent-index formulation is definitionally equivalent to infinitude
of the source-side large-gap index sets. -/
theorem maynardUnbounded_iff_infinite :
    MaynardUnbounded ↔ ∀ C : ℝ, 0 < C →
      {n : ℕ | (primeGap n : ℝ) > C * maynardScale n}.Infinite := by
  simp only [MaynardUnbounded, Nat.frequently_atTop_iff_infinite]

/-- Statement fidelity: the source-side cast of the natural gap is exactly
Maynard's real difference of consecutive enumerated primes. -/
theorem maynardUnbounded_iff_real_sub :
    MaynardUnbounded ↔ ∀ C : ℝ, 0 < C → ∃ᶠ n in atTop,
      ((n + 1).nth Nat.Prime : ℝ) - (n.nth Nat.Prime : ℝ) > C * maynardScale n := by
  simp only [MaynardUnbounded, primeGap_cast]

/-- A source event at constant `2*C`, together with an eventual lower
comparison of scales, gives the target event at constant `C`. -/
theorem infinite_of_infinite_double_scale {d a b : ℕ → ℝ} {C : ℝ}
    (hsource : {n : ℕ | d n > (2 * C) * a n}.Infinite)
    (hab : ∀ᶠ n in atTop, C * b n ≤ (2 * C) * a n) :
    {n : ℕ | d n > C * b n}.Infinite := by
  rw [← Nat.frequently_atTop_iff_infinite] at hsource ⊢
  exact (hsource.and_eventually hab).mono fun n hn => lt_of_le_of_lt hn.2 hn.1

/-- Infinite normalized large gaps transfer across asymptotically equivalent
scales, provided the target scale is eventually nonnegative. -/
theorem infinite_gap_of_scale_isEquivalent {d a b : ℕ → ℝ}
    (hscale : a ~[atTop] b) (hb : ∀ᶠ n in atTop, 0 ≤ b n)
    (hsource : ∀ C : ℝ, 0 < C → {n : ℕ | d n > C * a n}.Infinite)
    {C : ℝ} (hC : 0 < C) : {n : ℕ | d n > C * b n}.Infinite := by
  obtain ⟨φ, hφ, heq⟩ := hscale.exists_eq_mul
  apply infinite_of_infinite_double_scale (hsource (2 * C) (by positivity))
  filter_upwards [hφ.eventually_const_lt (show (1 : ℝ) / 2 < 1 by norm_num),
    hb, heq] with n hφn hbn heqn
  have hlower : b n ≤ 2 * a n := by
    change a n = φ n * b n at heqn
    rw [heqn]
    nlinarith [mul_nonneg (sub_nonneg.mpr hφn.le) hbn]
  calc
    C * b n ≤ C * (2 * a n) := by gcongr
    _ = (2 * C) * a n := by ring

/-- The complete reduction from Maynard's unbounded normalized gaps to the
full frozen `MainTarget`, using exactly the logarithmic prime-index
asymptotic as its analytic indexing input. -/
theorem mainTarget_of_maynardUnbounded_of_log
    (hlog : nthPrimeLog ~[atTop] (fun n : ℕ => log (n : ℝ)))
    (hgap : MaynardUnbounded) : MainTarget := by
  intro C hC
  rw [erdos4For_iff_largeGapScale]
  apply infinite_gap_of_scale_isEquivalent
    (maynardScale_isEquivalent_largeGapScale hlog) _ _ hC
  · filter_upwards [eventually_gt_atTop ⌈exp (exp (exp 1))⌉₊] with n hn
    exact (scaleRegular_nat_of_large ((Nat.le_ceil _).trans_lt (by exact_mod_cast hn))).largeGapScale_pos.le
  · intro D hD
    exact Nat.frequently_atTop_iff_infinite.mp (hgap D hD)

/-- Convenience form accepting the standard indexed prime-number-theorem
asymptotic directly. -/
theorem mainTarget_of_maynardUnbounded
    (hprime : (fun n : ℕ => (n.nth Nat.Prime : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) * log (n : ℝ)))
    (hgap : MaynardUnbounded) : MainTarget :=
  mainTarget_of_maynardUnbounded_of_log
    (nthPrimeLog_isEquivalent_log_of_prime_isEquivalent hprime) hgap

/-- Ratio form of the same reduction: Maynard's unbounded normalized limsup,
together with the indexed PNT, yields the complete frozen target. -/
theorem mainTarget_of_maynardRatioUnbounded
    (hprime : (fun n : ℕ => (n.nth Nat.Prime : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) * log (n : ℝ)))
    (hgap : MaynardRatioUnbounded) : MainTarget :=
  mainTarget_of_maynardUnbounded hprime (maynardUnbounded_of_ratioUnbounded hgap)

end Erdos4


/-- The checked reduction is unconditional apart from its two imported
analytic inputs. The parent remains open until those children are proved. -/
theorem solution : (∀ C > 0, Erdos4.Erdos4For C) := by
  exact Erdos4.mainTarget_of_maynardRatioUnbounded
    Erdos4Analytic.indexed_pnt
    (Erdos4.maynardRatioUnbounded_iff_erreal_limsup.mpr
      Erdos4Analytic.maynard_limsup)
