-- Prove2me | Definitions.hex_22.hex_82.Def_RNotes_PartI_Chapter03_RRConvergentBridge
-- name    : RNotes_PartI_Chapter03_RRConvergentBridge
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:15:29.013901+00:00
-- url     : https://prove2.me/theorems/2282c7a5-b023-56d8-9ce2-cce31d2419fb
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.RRConvergentBridge
-- statement:
--   Support module `RNotes.PartI.Chapter03.RRConvergentBridge` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 41 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.RRConvergentBridge of the rnote repository at 70aab5fc.

import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Literal RR continued fraction and Schur convergents (Q16912)

The finite literal nested fraction agrees with the Schur quotient on its
regular locus. For each fixed complex q with norm less than one, every
sufficiently deep literal approximant is regular.

The proof uses the small-coefficient forward recurrence inequality,
including the case where a shifted continuant has a zero at a late index.
This avoids incorrectly assuming that all finite nested fractions are
regular throughout the complex unit disk.

Key results:
1. K: forward continuant with first coefficient q^(k+1)
2. K_back: splitting identity on first partial numerator
3. K_eq_rrPoly, K_eq_rrPolyH: alignment with pinned G/H polynomials
4. TailRegular: every continuant on backward-evaluation diagonal is nonzero
5. cfTail_eq_continuant_of_regular: exact finite quotient on regular locus
6. Fapprox_eq_schur_of_regular: Fapprox is Schur quotient when regular
7. exists_regular_depth: every sufficiently deep literal nested fraction is regular
8. eventually_Fapprox_eq_schur: Fapprox eventually equals Schur quotient
9. Fapprox_tendsto_H_div_G: convergence on entire complex unit disk
10. F_eq_H_div_G, C_eq_G_div_H: limit identifications
11. cfTail_ofReal, rrApprox_ofReal, srApprox_ofReal: real-to-complex bridges
12. rrApprox_tendsto_real_H_div_G, srApprox_tendsto_real_H_div_G: real limits
-/

namespace RNotes.PartI.Chapter03.RRConvergentBridge

open Filter Topology
open RNotes.PartI.Chapter03
open RNotes.PartI.Chapter03.Entry_3_2_2
open RNotesQseries.PartII.Ch07

/-- Forward continuant with first coefficient q^(k+1).
The index n+1 corresponds to n partial numerators. -/
noncomputable def K (q : ℂ) (k : ℕ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1
  | n+2 => K q k (n+1) + q^(k+n+1)*K q k n

@[simp] lemma K_zero (q : ℂ) (k : ℕ) : K q k 0 = 1 := rfl
@[simp] lemma K_one (q : ℂ) (k : ℕ) : K q k 1 = 1 := rfl

lemma K_step (q : ℂ) (k n : ℕ) :
    K q k (n+2) = K q k (n+1)+q^(k+n+1)*K q k n := rfl

/-- Splitting the same continuant on its first rather than last
partial numerator. No field division appears in this identity. -/
theorem K_back (q : ℂ) :
    ∀ n k : ℕ,
      K q k (n+2) =
        K q (k+1) (n+1)+q^(k+1)*K q (k+2) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro k
      match n with
      | 0 =>
          simp [K_step]
      | 1 =>
          rw [show (1:ℕ)+2=1+2 by rfl, K_step q k 1,
            K_step q k 0, K_step q (k+1) 0]
          simp only [K_zero,K_one,mul_one,Nat.add_zero]
          rw [show k+1+1=k+2 by omega]
          ring_nf <;> simp only [K_one] <;> ring
      | m+2 =>
          rw [K_step q k (m+2)]
          rw [show m+2+1=(m+1)+2 by omega,
            ih (m+1) (by omega) k, ih m (by omega) k]
          rw [K_step q (k+1) (m+1), K_step q (k+2) m]
          rw [show (k+1)+(m+1)+1=k+(m+2)+1 by omega,
            show (k+2)+m+1=k+(m+2)+1 by omega]
          ring

/-- Align the actual forward recursion with the pinned G-polynomial. -/
theorem K_eq_rrPoly (q : ℂ) (n : ℕ) :
    K q 0 n = rrPoly q n := by
  symm
  refine rrPoly_eq_of_recurrence q (K q 0) rfl rfl ?_ n
  intro j
  simpa only [Nat.zero_add] using K_step q 0 j

/-- Align the shifted recursion with the pinned H-polynomial. -/
theorem K_eq_rrPolyH (q : ℂ) (n : ℕ) :
    K q 1 n = rrPolyH q n := by
  symm
  refine rrPolyH_eq_of_recurrence q (K q 1) rfl rfl ?_ n
  intro j
  simpa only [show 1+j+1=j+2 by omega] using K_step q 1 j

/-- All continuants at q=0 are one (all recurrence weights have
strictly positive exponent). -/
lemma K_at_zero (k : ℕ) : ∀ n : ℕ, K 0 k n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      match n with
      | 0 => rfl
      | 1 => rfl
      | m+2 =>
          rw [K_step,zero_pow (by omega : k+m+1 ≠ 0),
            zero_mul,add_zero]
          exact ih (m+1) (by omega)

/-! ## Finite division bridge -/

/-- Every continuant on the backward-evaluation diagonal is nonzero.
This is stronger than merely having a nonzero final denominator. -/
def TailRegular (q : ℂ) (n k : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ n+1 → K q (k+i) (n+1-i) ≠ 0

lemma TailRegular.head {q : ℂ} {n k : ℕ}
    (h : TailRegular q n k) : K q k (n+1) ≠ 0 := by
  simpa only [Nat.add_zero,Nat.sub_zero] using h 0 (by omega)

lemma TailRegular.den {q : ℂ} {n k : ℕ}
    (h : TailRegular q n k) : K q (k+1) n ≠ 0 := by
  simpa only [show n+1-1=n by omega] using h 1 (by omega)

lemma TailRegular.next {q : ℂ} {n k : ℕ}
    (h : TailRegular q (n+1) k) : TailRegular q n (k+1) := by
  intro i hi
  have hh := h (i+1) (by omega)
  simpa only [show k+(i+1)=k+1+i by omega,
    show n+1+1-(i+1)=n+1-i by omega] using hh

/-- The exact finite backward-tail quotient on its regular locus. -/
theorem cfTail_eq_continuant_of_regular (q : ℂ) :
    ∀ n k : ℕ, TailRegular q n k →
      cfTail q n k = K q k (n+1)/K q (k+1) n := by
  intro n
  induction n with
  | zero =>
      intro k _
      simp [cfTail]
  | succ n ih =>
      intro k h
      have hsub := TailRegular.next h
      change 1+q^(k+1)/cfTail q n (k+1) =
        K q k (n+2)/K q (k+1) (n+1)
      rw [ih (k+1) hsub,K_back q n k]
      field_simp [TailRegular.head hsub,TailRegular.den hsub] <;> ring

/-- The original Chapter03 Fapprox is the finite Schur quotient
whenever its literal nested evaluation is regular. -/
theorem Fapprox_eq_schur_of_regular (q : ℂ) (n : ℕ)
    (h : TailRegular q n 0) :
    Fapprox q n = rrPolyH q n / rrPoly q (n+1) := by
  rw [Fapprox,cfTail_eq_continuant_of_regular q n 0 h,
    ← K_eq_rrPolyH q n,← K_eq_rrPoly q (n+1)]
  field_simp [TailRegular.head h,TailRegular.den h] <;> ring

/-! ## Eventual regularity on the full complex disk -/

/-- A zero cannot be followed by another zero when q is nonzero. -/
lemma K_next_ne_zero (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) :
    ∀ n : ℕ, K q k n = 0 → K q k (n+1) ≠ 0 := by
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      intro h1 h2
      have hm : q^(k+n+1)*K q k n = 0 := by
        have hh : K q k (n+2) = 0 := h2
        rw [K_step,h1,zero_add] at hh
        exact hh
      exact ih ((mul_eq_zero.mp hm).resolve_left
        (pow_ne_zero _ hq0)) h1

/-- A small coefficient preserves a nonzero current continuant
and the relation norm(previous) <= 2 * norm(current). -/
private lemma K_good_step (q : ℂ) (k n : ℕ)
    (hc : ‖q^(k+n+1)‖ ≤ (1/4:ℝ))
    (hn : K q k (n+1) ≠ 0)
    (hr : ‖K q k n‖ ≤ 2*‖K q k (n+1)‖) :
    K q k (n+2) ≠ 0 ∧
      ‖K q k (n+1)‖ ≤ 2*‖K q k (n+2)‖ := by
  have hm : ‖q^(k+n+1)*K q k n‖ ≤ (1/2:ℝ)*‖K q k (n+1)‖ := by
    rw [norm_mul]
    calc
      ‖q^(k+n+1)‖*‖K q k n‖ ≤ (1/4:ℝ)*‖K q k n‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ ≤ (1/4:ℝ)*(2*‖K q k (n+1)‖) :=
        mul_le_mul_of_nonneg_left hr (by norm_num)
      _ = _ := by ring
  have he : K q k (n+2)-q^(k+n+1)*K q k n = K q k (n+1) := by
    rw [K_step]
    ring
  have htri : ‖K q k (n+1)‖ ≤
      ‖K q k (n+2)‖+‖q^(k+n+1)*K q k n‖ := by
    simpa only [he] using
      norm_sub_le (K q k (n+2)) (q^(k+n+1)*K q k n)
  have hr' : ‖K q k (n+1)‖ ≤ 2*‖K q k (n+2)‖ := by
    linarith only [hm,htri]
  refine ⟨?_,hr'⟩
  intro hz
  rw [hz,norm_zero,mul_zero] at hr'
  have hp : 0 < ‖K q k (n+1)‖ := norm_pos_iff.mpr hn
  linarith only [hp,hr']

/-- Iterate the same inequality starting at an arbitrary index. -/
private lemma K_good_run (q : ℂ) (k N : ℕ)
    (hc : ∀ n : ℕ, N ≤ n → ‖q^(k+n+1)‖ ≤ (1/4:ℝ))
    (h0 : K q k (N+1) ≠ 0)
    (hr : ‖K q k N‖ ≤ 2*‖K q k (N+1)‖) :
    ∀ j : ℕ,
      K q k (N+j+1) ≠ 0 ∧
        ‖K q k (N+j)‖ ≤ 2*‖K q k (N+j+1)‖ := by
  intro j
  induction j with
  | zero =>
      simpa only [Nat.add_zero] using And.intro h0 hr
  | succ j ih =>
      have hh := K_good_step q k (N+j)
        (hc (N+j) (by omega)) ih.1 ih.2
      simpa only [Nat.add_succ] using hh

/-- A uniform cutoff in the exponent beyond which the recurrence
coefficient has norm at most one quarter. -/
lemma exists_small_power_cutoff (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ L : ℕ, ∀ m : ℕ, L ≤ m → ‖q^m‖ ≤ (1/4:ℝ) := by
  have ht : Tendsto (fun m : ℕ => ‖q‖^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  have he : ∀ᶠ m : ℕ in atTop, ‖q‖^m ≤ (1/4:ℝ) :=
    ht.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1/4))
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp he
  refine ⟨L,?_⟩
  intro m hm
  rw [norm_pow]
  exact hL m hm

/-- At large starting index, every length is regular. -/
theorem K_nonzero_of_large_start (q : ℂ) (L : ℕ)
    (hL : ∀ m : ℕ, L ≤ m → ‖q^m‖ ≤ (1/4:ℝ))
    (k : ℕ) (hk : L ≤ k) (n : ℕ) :
    K q k n ≠ 0 := by
  cases n with
  | zero => simp
  | succ n =>
      have hh := K_good_run q k 0
        (fun j _ => hL (k+j+1) (by omega))
        (by simp) (by norm_num) n
      simpa only [Nat.zero_add,Nat.succ_eq_add_one] using hh.1

/-- A fixed shifted continuant has only finitely many zero lengths.
If a zero occurs after the small-coefficient cutoff, its successor
is nonzero, and the forward propagation makes it the last zero. -/
theorem K_eventually_nonzero_of_cutoff (q : ℂ) (hq0 : q ≠ 0)
    (L : ℕ) (hL : ∀ m : ℕ, L ≤ m → ‖q^m‖ ≤ (1/4:ℝ))
    (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K q k n ≠ 0 := by
  by_cases hex : ∃ m : ℕ, L ≤ m ∧ K q k m = 0
  · obtain ⟨m,hm,hzero⟩ := hex
    have hnext := K_next_ne_zero q hq0 k m hzero
    have hrel : ‖K q k m‖ ≤ 2*‖K q k (m+1)‖ := by
      rw [hzero,norm_zero]
      positivity
    have hrun := K_good_run q k m
      (fun j hj => hL (k+j+1) (by omega)) hnext hrel
    refine ⟨m+1,?_⟩
    intro n hn
    have hh := (hrun (n-(m+1))).1
    simpa only [show m+(n-(m+1))+1=n by omega] using hh
  · refine ⟨L,?_⟩
    intro n hn hz
    exact hex ⟨n,hn,hz⟩

/-- Finite intersection of the eventual bounds over the starting indices
below B. This avoids any claim of uniformity over all complex q. -/
private lemma K_uniform_short_starts (q : ℂ) (hq0 : q ≠ 0)
    (L : ℕ) (hL : ∀ m : ℕ, L ≤ m → ‖q^m‖ ≤ (1/4:ℝ)) :
    ∀ B : ℕ, ∃ N : ℕ, ∀ k : ℕ, k < B →
      ∀ n : ℕ, N ≤ n → K q k n ≠ 0 := by
  intro B
  induction B with
  | zero =>
      refine ⟨0,?_⟩
      intro k hk
      omega
  | succ B ih =>
      obtain ⟨N,hN⟩ := ih
      obtain ⟨M,hM⟩ := K_eventually_nonzero_of_cutoff q hq0 L hL B
      refine ⟨max N M,?_⟩
      intro k hk n hn
      by_cases h : k < B
      · exact hN k h n (le_trans (le_max_left N M) hn)
      · have he : k=B := by omega
        subst k
        exact hM n (le_trans (le_max_right N M) hn)

/-- Every sufficiently deep literal nested fraction is regular.
There is no additional regularity assumption in the convergence theorem. -/
theorem exists_regular_depth (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → TailRegular q n 0 := by
  by_cases hq0 : q = 0
  · subst q
    refine ⟨0,?_⟩
    intro n _ i _
    rw [K_at_zero]
    norm_num
  · obtain ⟨L,hL⟩ := exists_small_power_cutoff q hq
    obtain ⟨N,hN⟩ := K_uniform_short_starts q hq0 L hL L
    refine ⟨N+L,?_⟩
    intro n hn i hi
    change K q (0+i) (n+1-i) ≠ 0
    rw [Nat.zero_add]
    by_cases h : L ≤ i
    · exact K_nonzero_of_large_start q L hL i h (n+1-i)
    · exact hN i (by omega) (n+1-i) (by omega)

theorem eventually_TailRegular (q : ℂ) (hq : ‖q‖ < 1) :
    ∀ᶠ n : ℕ in atTop, TailRegular q n 0 := by
  obtain ⟨N,hN⟩ := exists_regular_depth q hq
  exact Filter.eventually_atTop.mpr ⟨N,hN⟩

theorem eventually_Fapprox_eq_schur (q : ℂ) (hq : ‖q‖ < 1) :
    Fapprox q =ᶠ[atTop]
      (fun n : ℕ => rrPolyH q n / rrPoly q (n+1)) := by
  filter_upwards [eventually_TailRegular q hq] with n hn
  exact Fapprox_eq_schur_of_regular q n hn

/-! ## Schur/Tannery limits and Entry 3.2.2 nonvanishing -/

private lemma norm_pow_lt (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ)
    (hn : n ≠ 0) : ‖q^n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

private lemma residue_ne_zero (q : ℂ) (hq : ‖q‖ < 1)
    (k : ℕ) (hk : k ≠ 0) : poch (q^k) (q^5) ≠ 0 :=
  RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
    (norm_pow_lt q hq k hk) (norm_pow_lt q hq 5 (by decide))

/-- Nonvanishing on the complete disk, from the proved product identity. -/
theorem G_ne_zero_disk (q : ℂ) (hq : ‖q‖ < 1) : G q ≠ 0 := by
  rw [entry_3_2_2_G q hq]
  have h1 : poch q (q^5) ≠ 0 := by
    simpa only [pow_one] using residue_ne_zero q hq 1 (by decide)
  exact div_ne_zero one_ne_zero (mul_ne_zero h1
    (residue_ne_zero q hq 4 (by decide)))

theorem H_ne_zero_disk (q : ℂ) (hq : ‖q‖ < 1) : H q ≠ 0 := by
  rw [entry_3_2_2_H q hq]
  exact div_ne_zero one_ne_zero (mul_ne_zero
    (residue_ne_zero q hq 2 (by decide))
    (residue_ne_zero q hq 3 (by decide)))

theorem rrPoly_tendsto_G (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (rrPoly q) atTop (𝓝 (G q)) := by
  have hfun : rrPoly q = (fun N : ℕ => schurSum q N) := by
    funext N
    exact rrPoly_eq_schurSum q N
  rw [hfun,G_eq_upstream]
  simpa only [RNotes.Upstream.rogersRamanujanFirstSeries] using
    tendsto_schurSum_rrJInf q hq

theorem rrPolyH_tendsto_H (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (rrPolyH q) atTop (𝓝 (H q)) := by
  have hfun : rrPolyH q = (fun N : ℕ => schurSumH q N) := by
    funext N
    exact rrPolyH_eq_schurSumH q N
  rw [hfun,H_eq_upstream]
  simpa only [RNotes.Upstream.rogersRamanujanSecondSeries] using
    tendsto_schurSumH_rrJInf q hq

theorem rrPoly_succ_tendsto_G (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => rrPoly q (n+1)) atTop (𝓝 (G q)) := by
  have hshift : Tendsto (fun n : ℕ => n+1) atTop atTop := by
    apply tendsto_atTop_atTop.2
    intro b
    exact ⟨b,fun n hn => by omega⟩
  exact (rrPoly_tendsto_G q hq).comp hshift

theorem schur_quotient_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => rrPolyH q n / rrPoly q (n+1))
      atTop (𝓝 (H q / G q)) :=
  (rrPolyH_tendsto_H q hq).div (rrPoly_succ_tendsto_G q hq)
    (G_ne_zero_disk q hq)

/-- Headline theorem: convergence of the ORIGINAL literal Fapprox
on the entire complex unit disk, including q=0. -/
theorem Fapprox_tendsto_H_div_G (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (Fapprox q) atTop (𝓝 (H q / G q)) :=
  (tendsto_congr' (eventually_Fapprox_eq_schur q hq)).2
    (schur_quotient_tendsto q hq)

/-- Identify the actual limit, not an unrelated totalized value. -/
theorem F_eq_H_div_G (q : ℂ) (hq : ‖q‖ < 1) :
    F q = H q / G q :=
  F_eq_of_tendsto (Fapprox_tendsto_H_div_G q hq)

theorem F_ne_zero_disk (q : ℂ) (hq : ‖q‖ < 1) : F q ≠ 0 := by
  rw [F_eq_H_div_G q hq]
  exact div_ne_zero (H_ne_zero_disk q hq) (G_ne_zero_disk q hq)

/-- The reciprocal identification. All required nonvanishing facts
are established above, rather than assumed as new hypotheses. -/
theorem C_eq_G_div_H (q : ℂ) (hq : ‖q‖ < 1) :
    C q = G q / H q := by
  rw [C,F_eq_H_div_G q hq]
  field_simp [G_ne_zero_disk q hq,H_ne_zero_disk q hq] <;> ring

/-! ## Real-to-complex bridge for the literal Chapter 2 recursion -/

/-- This transport is unconditional, since the embedding of real fields
preserves even totalized division. No nonzero premise is needed for casts. -/
theorem cfTail_ofReal (x : ℝ) (n k : ℕ) :
    (RNotes.PartI.Chapter02.cfTail x n k : ℂ) =
      cfTail (x:ℂ) n k := by
  induction n generalizing k with
  | zero =>
      simp [RNotes.PartI.Chapter02.cfTail,cfTail]
  | succ n ih =>
      simp only [RNotes.PartI.Chapter02.cfTail,cfTail,
        Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_div,
        Complex.ofReal_pow,ih]

/-- The real fifth-root prefactor is retained exactly as in Chapter02.Basic. -/
theorem rrApprox_ofReal (q : ℝ) (n : ℕ) :
    (RNotes.PartI.Chapter02.rrApprox q n : ℂ) =
      ((q^((1:ℝ)/5):ℝ):ℂ)*Fapprox (q:ℂ) n := by
  rw [RNotes.PartI.Chapter02.rrApprox,Complex.ofReal_div,
    cfTail_ofReal,Fapprox]
  simp only [div_eq_mul_inv,one_mul]

/-- The signed real approximant uses the negative nome, but the SAME
positive real fifth-root factor; no principal complex fifth root occurs. -/
theorem srApprox_ofReal (q : ℝ) (n : ℕ) :
    (RNotes.PartI.Chapter02.srApprox q n : ℂ) =
      ((q^((1:ℝ)/5):ℝ):ℂ)*Fapprox (-(q:ℂ)) n := by
  rw [RNotes.PartI.Chapter02.srApprox,Complex.ofReal_div,
    cfTail_ofReal,Complex.ofReal_neg,Fapprox]
  simp only [div_eq_mul_inv,one_mul]

/-- Optional real downstream limit, extracted by continuous real part. -/
theorem rrApprox_tendsto_real_H_div_G (q : ℝ)
    (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (RNotes.PartI.Chapter02.rrApprox q) atTop
      (𝓝 (q^((1:ℝ)/5)*(H (q:ℂ)/G (q:ℂ)).re)) := by
  have hqc : ‖(q:ℂ)‖ < 1 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq] using hq1
  let a : ℝ := q^((1:ℝ)/5)
  have hc : Tendsto (fun n : ℕ =>
      (RNotes.PartI.Chapter02.rrApprox q n : ℂ)) atTop
      (𝓝 ((a:ℂ)*(H (q:ℂ)/G (q:ℂ)))) := by
    have hh : Tendsto (fun n : ℕ => (a:ℂ)*Fapprox (q:ℂ) n)
        atTop (𝓝 ((a:ℂ)*(H (q:ℂ)/G (q:ℂ)))) :=
      (tendsto_const_nhds (x := (a:ℂ))).mul
        (Fapprox_tendsto_H_div_G (q:ℂ) hqc)
    simpa only [a,rrApprox_ofReal] using hh
  have hr := (Complex.continuous_re.tendsto _).comp hc
  simpa only [Function.comp_def,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero,a] using hr

theorem srApprox_tendsto_real_H_div_G (q : ℝ)
    (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (RNotes.PartI.Chapter02.srApprox q) atTop
      (𝓝 (q^((1:ℝ)/5)*(H (-(q:ℂ))/G (-(q:ℂ))).re)) := by
  have hqc : ‖(-(q:ℂ))‖ < 1 := by
    simpa only [norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hq] using hq1
  let a : ℝ := q^((1:ℝ)/5)
  have hc : Tendsto (fun n : ℕ =>
      (RNotes.PartI.Chapter02.srApprox q n : ℂ)) atTop
      (𝓝 ((a:ℂ)*(H (-(q:ℂ))/G (-(q:ℂ))))) := by
    have hh : Tendsto (fun n : ℕ => (a:ℂ)*Fapprox (-(q:ℂ)) n)
        atTop (𝓝 ((a:ℂ)*(H (-(q:ℂ))/G (-(q:ℂ))))) :=
      (tendsto_const_nhds (x := (a:ℂ))).mul
        (Fapprox_tendsto_H_div_G (-(q:ℂ)) hqc)
    simpa only [a,srApprox_ofReal] using hh
  have hr := (Complex.continuous_re.tendsto _).comp hc
  simpa only [Function.comp_def,Complex.ofReal_re,Complex.mul_re,
    Complex.ofReal_im,zero_mul,sub_zero,a] using hr

end RNotes.PartI.Chapter03.RRConvergentBridge


