-- Prove2me | Definitions.hex_70.hex_6e.Def_RNotes_PartII_Chapter02_FiniteConfluentSears
-- name    : RNotes_PartII_Chapter02_FiniteConfluentSears
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:12:46.562241+00:00
-- url     : https://prove2.me/theorems/706ea5a9-70ed-50c0-9342-d7de13ab5447
-- title:
--   Lost Notebook formalization support module PartII.Chapter02.FiniteConfluentSears
-- statement:
--   Support module `RNotes.PartII.Chapter02.FiniteConfluentSears` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter02.FiniteConfluentSears of the rnote repository at 10f18208.

import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Definitions.hex_a6.hex_03.Def_RNotes_PartII_Chapter01_Entry_1_6_1
import Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# A finite confluent Sears identity

This file develops the denominator-free finite algebra used in Entry 2.2.3.
The source obtains that entry by sending a parameter in Sears--Thomae to
infinity.  Here we instead prove the finite coefficient identity directly.
This route is elementary, remains valid at `q = 0` and at roots of unity, and
does not cancel any finite q-Pochhammer factor.

The main calculation expands a shifted finite q-product and regroups the
resulting finite double sum by total degree.  Two polynomial identities then
evaluate each antidiagonal: associativity of Gaussian choices and a
homogeneous terminating q-Chu identity.
-/

namespace RNotes.PartII.Chapter02.FiniteConfluentSears

open RNotes
open scoped BigOperators

private abbrev backwardTriangular :=
  Chapter01.Entry_1_6_1.backwardTriangular

/-! ## Exponents in the shifted finite product -/

/-- The backward triangular exponent gains `r` at the next index. -/
theorem backwardTriangular_succ (r : ℕ) :
    backwardTriangular (r + 1) = backwardTriangular r + r := by
  change Chapter01.Entry_1_6_1.backwardTriangular (r + 1) =
    Chapter01.Entry_1_6_1.backwardTriangular r + r
  have hprev := Chapter01.Entry_1_6_1.backwardTriangular_add r
  have hnext := Chapter01.Entry_1_6_1.backwardTriangular_add (r + 1)
  have htri := RNotesQseries.triangular_succ r
  change RNotesQseries.triangular (r + 1) =
    RNotesQseries.triangular r + (r + 1) at htri
  omega

/-- The exponent produced by a shifted Euler factor completes the forward
triangular exponent on the total degree `n + r`. -/
theorem triangular_add_backward (n r : ℕ) :
    RNotesQseries.triangular n + backwardTriangular r +
        (n + 1) * r =
      RNotesQseries.triangular (n + r) := by
  induction r with
  | zero =>
      simp [backwardTriangular,
        Chapter01.Entry_1_6_1.backwardTriangular]
  | succ r ih =>
      rw [backwardTriangular_succ, Nat.mul_succ]
      rw [show n + (r + 1) = (n + r) + 1 by omega,
        RNotesQseries.triangular_succ, ← ih]
      omega

/-- Expanding the shifted tail `(-c*q^(n+1);q)_m` exposes precisely the
cross-power needed for total-degree regrouping.  The two signs cancel, so the
formula contains only positive powers of `c`. -/
theorem finiteQPoch_neg_qshift_expansion (c q : ℂ) (n m : ℕ) :
    RNotes.Upstream.finiteQPoch (-c * q ^ (n + 1)) q m =
      ∑ r ∈ Finset.range (m + 1),
        RNotes.Upstream.gaussianBinomial q m r * c ^ r *
          q ^ (backwardTriangular r + (n + 1) * r) := by
  rw [RNotes.Upstream.finiteQPoch_qBinomialExpansion]
  apply Finset.sum_congr rfl
  intro r _
  have hsign : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
    rw [← pow_add, show r + r = 2 * r by omega, pow_mul]
    norm_num
  have hparameter :
      (-1 : ℂ) ^ r * (-c * q ^ (n + 1)) ^ r =
        c ^ r * q ^ ((n + 1) * r) := by
    rw [show -c * q ^ (n + 1) =
      (-1 : ℂ) * c * q ^ (n + 1) by ring,
      mul_pow, mul_pow]
    calc
      (-1 : ℂ) ^ r *
          ((-1 : ℂ) ^ r * c ^ r * (q ^ (n + 1)) ^ r) =
        ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) *
          c ^ r * (q ^ (n + 1)) ^ r := by ring
      _ = c ^ r * (q ^ (n + 1)) ^ r := by rw [hsign]; ring
      _ = c ^ r * q ^ ((n + 1) * r) := by rw [pow_mul]
  rw [show r * (r - 1) / 2 = backwardTriangular r by rfl]
  calc
    RNotes.Upstream.gaussianBinomial q m r * q ^ backwardTriangular r *
          (-1 : ℂ) ^ r * (-c * q ^ (n + 1)) ^ r =
        RNotes.Upstream.gaussianBinomial q m r * q ^ backwardTriangular r *
          ((-1 : ℂ) ^ r * (-c * q ^ (n + 1)) ^ r) := by ring
    _ = RNotes.Upstream.gaussianBinomial q m r * q ^ backwardTriangular r *
          (c ^ r * q ^ ((n + 1) * r)) := by rw [hparameter]
    _ = RNotes.Upstream.gaussianBinomial q m r * c ^ r *
          (q ^ backwardTriangular r * q ^ ((n + 1) * r)) := by ring
    _ = RNotes.Upstream.gaussianBinomial q m r * c ^ r *
          q ^ (backwardTriangular r + (n + 1) * r) := by
      rw [pow_add]

/-- Reindex the finite triangle from coordinates `(n,r)` to total degree
`s=n+r` and the first coordinate `n`. -/
theorem sum_triangle_reindex (k : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ n ∈ Finset.range (k + 1),
      ∑ r ∈ Finset.range (k - n + 1), f n r) =
    ∑ s ∈ Finset.range (k + 1),
      ∑ n ∈ Finset.range (s + 1), f n (s - n) := by
  let left : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (k + 1)).sigma
      (fun n => Finset.range (k - n + 1))
  let right : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (k + 1)).sigma
      (fun s => Finset.range (s + 1))
  rw [Finset.sum_sigma', Finset.sum_sigma']
  change (∑ x ∈ left, f x.1 x.2) =
    ∑ x ∈ right, f x.2 (x.1 - x.2)
  refine Finset.sum_bij'
    (fun x _ => ⟨x.1 + x.2, x.1⟩)
    (fun x _ => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [left, right, Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · intro x hx
    simp only [left, right, Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · intro x hx
    rcases x with ⟨n, r⟩
    simp only [left, Finset.mem_sigma, Finset.mem_range] at hx
    simp
  · intro x hx
    rcases x with ⟨s, n⟩
    simp only [right, Finset.mem_sigma, Finset.mem_range] at hx
    have hn : n ≤ s := by omega
    exact Sigma.ext (Nat.add_sub_of_le hn) (heq_of_eq rfl)
  · intro x hx
    simp only [left, Finset.mem_sigma, Finset.mem_range] at hx
    simp

/-! ## Polynomial Gaussian identities -/

/-- Choosing `n` objects and then `r` more objects is the same Gaussian
choice as choosing all `n+r` objects and then choosing the first `n` among
them.  The proof is purely recursive.  In particular, it does not cancel
finite q-Pochhammer products and is valid at roots of unity. -/
theorem gaussian_choose_nested (q : ℂ) (k n r : ℕ)
    (h : n + r ≤ k) :
    RNotes.Upstream.gaussianBinomial q k n *
        RNotes.Upstream.gaussianBinomial q (k - n) r =
      RNotes.Upstream.gaussianBinomial q k (n + r) *
        RNotes.Upstream.gaussianBinomial q (n + r) n := by
  induction k generalizing n r with
  | zero =>
      have hn : n = 0 := by omega
      have hr : r = 0 := by omega
      subst n
      subst r
      simp
  | succ k ih =>
      cases n with
      | zero => simp
      | succ n =>
          cases r with
          | zero => simp
          | succ r =>
              have hn_le : n ≤ k := by omega
              have hsum_le : n + r + 1 ≤ k := by omega
              have hr_le : r ≤ k - n - 1 := by omega
              have hsub : (k + 1) - (n + 1) = k - n := by omega
              have hsum : (n + 1) + (r + 1) = n + r + 2 := by omega
              have hkn1 : k - (n + 1) = k - n - 1 := by omega
              rw [hsub, hsum]
              have hpascal_n :
                  RNotes.Upstream.gaussianBinomial q (k + 1) (n + 1) =
                    q ^ (n + 1) *
                        RNotes.Upstream.gaussianBinomial q k (n + 1) +
                      RNotes.Upstream.gaussianBinomial q k n :=
                RNotes.Upstream.gaussianBinomial_pascal q k n hn_le
              have hpascal_r :
                  RNotes.Upstream.gaussianBinomial q (k - n) (r + 1) =
                    q ^ (r + 1) *
                        RNotes.Upstream.gaussianBinomial
                          q (k - n - 1) (r + 1) +
                      RNotes.Upstream.gaussianBinomial q (k - n - 1) r := by
                have hp := RNotes.Upstream.gaussianBinomial_pascal
                  q (k - n - 1) r hr_le
                have htop : k - n - 1 + 1 = k - n := by omega
                simpa [htop] using hp
              have hA :
                  RNotes.Upstream.gaussianBinomial q k (n + 1) *
                      RNotes.Upstream.gaussianBinomial q (k - n - 1) r =
                    RNotes.Upstream.gaussianBinomial q k (n + r + 1) *
                      RNotes.Upstream.gaussianBinomial
                        q (n + r + 1) (n + 1) := by
                have hA0 := ih (n + 1) r (by omega)
                have hsumA : n + 1 + r = n + r + 1 := by omega
                simpa [hkn1, hsumA] using hA0
              have hB :
                  RNotes.Upstream.gaussianBinomial q k n *
                      RNotes.Upstream.gaussianBinomial q (k - n) (r + 1) =
                    RNotes.Upstream.gaussianBinomial q k (n + r + 1) *
                      RNotes.Upstream.gaussianBinomial q (n + r + 1) n := by
                have hB0 := ih n (r + 1) (by omega)
                have hsumB : n + (r + 1) = n + r + 1 := by omega
                simpa [hsumB] using hB0
              have hC :
                  RNotes.Upstream.gaussianBinomial q k (n + 1) *
                      RNotes.Upstream.gaussianBinomial
                        q (k - n - 1) (r + 1) =
                    RNotes.Upstream.gaussianBinomial q k (n + r + 2) *
                      RNotes.Upstream.gaussianBinomial
                        q (n + r + 2) (n + 1) := by
                by_cases hinterior : n + r + 2 ≤ k
                · have hC0 := ih (n + 1) (r + 1) (by omega)
                  have hsumC : n + 1 + (r + 1) = n + r + 2 := by omega
                  simpa [hkn1, hsumC] using hC0
                · have hleft_zero :
                      RNotes.Upstream.gaussianBinomial
                          q (k - n - 1) (r + 1) = 0 := by
                    exact
                      RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt
                        q (by omega)
                  have hright_zero :
                      RNotes.Upstream.gaussianBinomial q k (n + r + 2) = 0 := by
                    exact
                      RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt
                        q (by omega)
                  rw [hleft_zero, hright_zero]
                  simp
              have hpascal_inner :
                  RNotes.Upstream.gaussianBinomial
                      q (n + r + 2) (n + 1) =
                    q ^ (n + 1) *
                        RNotes.Upstream.gaussianBinomial
                          q (n + r + 1) (n + 1) +
                      RNotes.Upstream.gaussianBinomial q (n + r + 1) n := by
                have hp := RNotes.Upstream.gaussianBinomial_pascal
                  q (n + r + 1) n (by omega)
                simpa [show n + r + 1 + 1 = n + r + 2 by omega] using hp
              have hpascal_sum :
                  RNotes.Upstream.gaussianBinomial q (k + 1) (n + r + 2) =
                    q ^ (n + r + 2) *
                        RNotes.Upstream.gaussianBinomial q k (n + r + 2) +
                      RNotes.Upstream.gaussianBinomial q k (n + r + 1) := by
                have hp := RNotes.Upstream.gaussianBinomial_pascal
                  q k (n + r + 1) hsum_le
                simpa [show n + r + 1 + 1 = n + r + 2 by omega] using hp
              have hpow :
                  q ^ (n + 1) * q ^ (r + 1) = q ^ (n + r + 2) := by
                rw [← pow_add]
                congr 1
              have hfirst :
                  RNotes.Upstream.gaussianBinomial q k (n + 1) *
                      RNotes.Upstream.gaussianBinomial q (k - n) (r + 1) =
                    q ^ (r + 1) *
                        (RNotes.Upstream.gaussianBinomial q k (n + 1) *
                          RNotes.Upstream.gaussianBinomial
                            q (k - n - 1) (r + 1)) +
                      RNotes.Upstream.gaussianBinomial q k (n + 1) *
                        RNotes.Upstream.gaussianBinomial q (k - n - 1) r := by
                rw [hpascal_r]
                ring
              calc
                RNotes.Upstream.gaussianBinomial q (k + 1) (n + 1) *
                      RNotes.Upstream.gaussianBinomial q (k - n) (r + 1) =
                    (q ^ (n + 1) *
                          RNotes.Upstream.gaussianBinomial q k (n + 1) +
                        RNotes.Upstream.gaussianBinomial q k n) *
                      RNotes.Upstream.gaussianBinomial q (k - n) (r + 1) := by
                  rw [hpascal_n]
                _ = q ^ (n + 1) *
                        (RNotes.Upstream.gaussianBinomial q k (n + 1) *
                          RNotes.Upstream.gaussianBinomial q (k - n) (r + 1)) +
                      RNotes.Upstream.gaussianBinomial q k n *
                        RNotes.Upstream.gaussianBinomial q (k - n) (r + 1) := by
                  ring
                _ = q ^ (n + 1) *
                        (q ^ (r + 1) *
                            (RNotes.Upstream.gaussianBinomial q k (n + 1) *
                              RNotes.Upstream.gaussianBinomial
                                q (k - n - 1) (r + 1)) +
                          RNotes.Upstream.gaussianBinomial q k (n + 1) *
                            RNotes.Upstream.gaussianBinomial q (k - n - 1) r) +
                      RNotes.Upstream.gaussianBinomial q k n *
                        RNotes.Upstream.gaussianBinomial q (k - n) (r + 1) := by
                  rw [hfirst]
                _ = (q ^ (n + 1) * q ^ (r + 1)) *
                        (RNotes.Upstream.gaussianBinomial q k (n + 1) *
                          RNotes.Upstream.gaussianBinomial
                            q (k - n - 1) (r + 1)) +
                      q ^ (n + 1) *
                        (RNotes.Upstream.gaussianBinomial q k (n + 1) *
                          RNotes.Upstream.gaussianBinomial q (k - n - 1) r) +
                      RNotes.Upstream.gaussianBinomial q k n *
                        RNotes.Upstream.gaussianBinomial q (k - n) (r + 1) := by
                  ring
                _ = q ^ (n + r + 2) *
                        (RNotes.Upstream.gaussianBinomial q k (n + 1) *
                          RNotes.Upstream.gaussianBinomial
                            q (k - n - 1) (r + 1)) +
                      q ^ (n + 1) *
                        (RNotes.Upstream.gaussianBinomial q k (n + 1) *
                          RNotes.Upstream.gaussianBinomial q (k - n - 1) r) +
                      RNotes.Upstream.gaussianBinomial q k n *
                        RNotes.Upstream.gaussianBinomial q (k - n) (r + 1) := by
                  rw [hpow]
                _ = q ^ (n + r + 2) *
                        (RNotes.Upstream.gaussianBinomial q k (n + r + 2) *
                          RNotes.Upstream.gaussianBinomial
                            q (n + r + 2) (n + 1)) +
                      q ^ (n + 1) *
                        (RNotes.Upstream.gaussianBinomial q k (n + r + 1) *
                          RNotes.Upstream.gaussianBinomial
                            q (n + r + 1) (n + 1)) +
                      RNotes.Upstream.gaussianBinomial q k (n + r + 1) *
                        RNotes.Upstream.gaussianBinomial q (n + r + 1) n := by
                  rw [hC, hA, hB]
                _ = q ^ (n + r + 2) *
                        (RNotes.Upstream.gaussianBinomial q k (n + r + 2) *
                          RNotes.Upstream.gaussianBinomial
                            q (n + r + 2) (n + 1)) +
                      RNotes.Upstream.gaussianBinomial q k (n + r + 1) *
                        (q ^ (n + 1) *
                            RNotes.Upstream.gaussianBinomial
                              q (n + r + 1) (n + 1) +
                          RNotes.Upstream.gaussianBinomial q (n + r + 1) n) := by
                  ring
                _ = q ^ (n + r + 2) *
                        (RNotes.Upstream.gaussianBinomial q k (n + r + 2) *
                          RNotes.Upstream.gaussianBinomial
                            q (n + r + 2) (n + 1)) +
                      RNotes.Upstream.gaussianBinomial q k (n + r + 1) *
                        RNotes.Upstream.gaussianBinomial
                          q (n + r + 2) (n + 1) := by
                  rw [← hpascal_inner]
                _ = (q ^ (n + r + 2) *
                          RNotes.Upstream.gaussianBinomial q k (n + r + 2) +
                        RNotes.Upstream.gaussianBinomial q k (n + r + 1)) *
                      RNotes.Upstream.gaussianBinomial
                        q (n + r + 2) (n + 1) := by
                  ring
                _ = RNotes.Upstream.gaussianBinomial q (k + 1) (n + r + 2) *
                    RNotes.Upstream.gaussianBinomial
                      q (n + r + 2) (n + 1) := by
                  rw [← hpascal_sum]

/-! ## Homogeneous terminating q-Chu -/

/-- Shift the positive-index part of a Gaussian row down by one place.  The
terminal coefficient `[s choose s+1]_q` vanishes polynomially. -/
theorem gaussian_pascal_sum (q : ℂ) (s : ℕ) (f : ℕ → ℂ) :
    f 0 +
        ∑ k ∈ Finset.range (s + 1),
          q ^ (k + 1) * RNotes.Upstream.gaussianBinomial q s (k + 1) *
            f (k + 1) =
      ∑ k ∈ Finset.range (s + 1),
        q ^ k * RNotes.Upstream.gaussianBinomial q s k * f k := by
  calc
    f 0 +
          ∑ k ∈ Finset.range (s + 1),
            q ^ (k + 1) * RNotes.Upstream.gaussianBinomial q s (k + 1) *
              f (k + 1) =
        f 0 +
          ∑ k ∈ Finset.range s,
            q ^ (k + 1) * RNotes.Upstream.gaussianBinomial q s (k + 1) *
              f (k + 1) := by
      rw [Finset.sum_range_succ]
      simp [RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt]
    _ = ∑ k ∈ Finset.range (s + 1),
          q ^ k * RNotes.Upstream.gaussianBinomial q s k * f k := by
      rw [Finset.sum_range_succ']
      simp
      ring

/-- The finite homogeneous q-Chu sum.  Homogenization removes the apparent
ratio in the usual terminating q-Chu formula. -/
noncomputable def homogeneousQChuSum (q a y : ℂ) (s : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (s + 1),
    RNotes.Upstream.gaussianBinomial q s n *
      Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q n *
        y ^ (s - n)

/-- Pascal's recurrence and the last factor of the homogeneous product give
`S_(s+1) = a*S_s`.  The unwanted terms cancel as finite polynomial sums. -/
theorem homogeneousQChuSum_succ (q a y : ℂ) (s : ℕ) :
    homogeneousQChuSum q a y (s + 1) =
      a * homogeneousQChuSum q a y s := by
  have hsplit :
      (∑ n ∈ Finset.range ((s + 1) + 1),
          RNotes.Upstream.gaussianBinomial q (s + 1) n *
            Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q n *
              y ^ (s + 1 - n)) =
        y ^ (s + 1) +
          ∑ k ∈ Finset.range (s + 1),
            (q ^ (k + 1) *
                  RNotes.Upstream.gaussianBinomial q s (k + 1) +
                RNotes.Upstream.gaussianBinomial q s k) *
              Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q (k + 1) *
                y ^ (s + 1 - (k + 1)) := by
    conv_lhs => rw [Finset.sum_range_succ', add_comm]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro k hk
      have hks : k ≤ s := by
        have := Finset.mem_range.mp hk
        omega
      rw [RNotes.Upstream.gaussianBinomial_pascal q s k hks]
  have hfirst :
      y ^ (s + 1) +
          ∑ k ∈ Finset.range (s + 1),
            q ^ (k + 1) *
                RNotes.Upstream.gaussianBinomial q s (k + 1) *
              (Chapter01.Entry_1_3_2.scaledFinitePoch
                  a (-y) q (k + 1) * y ^ (s + 1 - (k + 1))) =
        ∑ k ∈ Finset.range (s + 1),
          q ^ k * RNotes.Upstream.gaussianBinomial q s k *
            (Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q k *
              y ^ (s + 1 - k)) := by
    simpa using
      (gaussian_pascal_sum q s (fun n =>
        Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q n *
          y ^ (s + 1 - n)))
  have hsecond :
      (∑ k ∈ Finset.range (s + 1),
          RNotes.Upstream.gaussianBinomial q s k *
            (Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q (k + 1) *
              y ^ (s + 1 - (k + 1)))) =
        a *
            (∑ k ∈ Finset.range (s + 1),
              RNotes.Upstream.gaussianBinomial q s k *
                Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q k *
                  y ^ (s - k)) -
          ∑ k ∈ Finset.range (s + 1),
            q ^ k * RNotes.Upstream.gaussianBinomial q s k *
              (Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q k *
                y ^ (s + 1 - k)) := by
    calc
      (∑ k ∈ Finset.range (s + 1),
          RNotes.Upstream.gaussianBinomial q s k *
            (Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q (k + 1) *
              y ^ (s + 1 - (k + 1)))) =
        ∑ k ∈ Finset.range (s + 1),
          (a *
              (RNotes.Upstream.gaussianBinomial q s k *
                Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q k *
                  y ^ (s - k)) -
            q ^ k * RNotes.Upstream.gaussianBinomial q s k *
              (Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q k *
                y ^ (s + 1 - k))) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hks : k ≤ s := by
          have := Finset.mem_range.mp hk
          omega
        have hsub₁ : s + 1 - (k + 1) = s - k := by omega
        have hsub₂ : s + 1 - k = (s - k) + 1 := by omega
        rw [Chapter01.Entry_1_3_2.scaledFinitePoch_succ,
          hsub₁, hsub₂, pow_succ]
        ring
      _ =
          (∑ k ∈ Finset.range (s + 1),
            a *
              (RNotes.Upstream.gaussianBinomial q s k *
                Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q k *
                  y ^ (s - k))) -
            ∑ k ∈ Finset.range (s + 1),
              q ^ k * RNotes.Upstream.gaussianBinomial q s k *
                (Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q k *
                  y ^ (s + 1 - k)) := by
        rw [Finset.sum_sub_distrib]
      _ =
          a *
              (∑ k ∈ Finset.range (s + 1),
                RNotes.Upstream.gaussianBinomial q s k *
                  Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q k *
                    y ^ (s - k)) -
            ∑ k ∈ Finset.range (s + 1),
              q ^ k * RNotes.Upstream.gaussianBinomial q s k *
                (Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q k *
                  y ^ (s + 1 - k)) := by
        rw [Finset.mul_sum]
  unfold homogeneousQChuSum
  calc
    (∑ n ∈ Finset.range ((s + 1) + 1),
        RNotes.Upstream.gaussianBinomial q (s + 1) n *
          Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q n *
            y ^ (s + 1 - n)) =
      y ^ (s + 1) +
        ∑ k ∈ Finset.range (s + 1),
          (q ^ (k + 1) *
                RNotes.Upstream.gaussianBinomial q s (k + 1) +
              RNotes.Upstream.gaussianBinomial q s k) *
            Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q (k + 1) *
              y ^ (s + 1 - (k + 1)) := hsplit
    _ =
      (y ^ (s + 1) +
        ∑ k ∈ Finset.range (s + 1),
          q ^ (k + 1) * RNotes.Upstream.gaussianBinomial q s (k + 1) *
            (Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q (k + 1) *
              y ^ (s + 1 - (k + 1)))) +
        ∑ k ∈ Finset.range (s + 1),
          RNotes.Upstream.gaussianBinomial q s k *
            (Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q (k + 1) *
              y ^ (s + 1 - (k + 1))) := by
      rw [add_assoc]
      congr 1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ =
      (∑ k ∈ Finset.range (s + 1),
        q ^ k * RNotes.Upstream.gaussianBinomial q s k *
          (Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q k *
            y ^ (s + 1 - k))) +
        ∑ k ∈ Finset.range (s + 1),
          RNotes.Upstream.gaussianBinomial q s k *
            (Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q (k + 1) *
              y ^ (s + 1 - (k + 1))) := by
      rw [hfirst]
    _ =
      (∑ k ∈ Finset.range (s + 1),
        q ^ k * RNotes.Upstream.gaussianBinomial q s k *
          (Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q k *
            y ^ (s + 1 - k))) +
        (a *
            (∑ k ∈ Finset.range (s + 1),
              RNotes.Upstream.gaussianBinomial q s k *
                Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q k *
                  y ^ (s - k)) -
          ∑ k ∈ Finset.range (s + 1),
            q ^ k * RNotes.Upstream.gaussianBinomial q s k *
              (Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q k *
                y ^ (s + 1 - k))) := by
      rw [hsecond]
    _ =
      a *
        ∑ k ∈ Finset.range (s + 1),
          RNotes.Upstream.gaussianBinomial q s k *
            Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q k *
              y ^ (s - k) := by
      ring

/-- Homogeneous terminating q-Chu, valid for every complex base and without
any quotient notation. -/
theorem homogeneous_terminating_qChu (q a y : ℂ) (s : ℕ) :
    (∑ n ∈ Finset.range (s + 1),
      RNotes.Upstream.gaussianBinomial q s n *
        Chapter01.Entry_1_3_2.scaledFinitePoch a (-y) q n *
          y ^ (s - n)) =
      a ^ s := by
  change homogeneousQChuSum q a y s = a ^ s
  induction s with
  | zero => simp [homogeneousQChuSum]
  | succ s ih =>
      rw [homogeneousQChuSum_succ q a y s, ih, pow_succ]
      ring

/-! ## Evaluation of a total-degree slice -/

/-- After expanding the shifted finite product, a fixed total degree is a
homogeneous q-Chu sum.  Gaussian choice associativity separates the choice
of that total degree from its internal split. -/
theorem entry_2_2_3_antidiagonal (a b c q : ℂ) (k s : ℕ) (hs : s ≤ k) :
    (∑ n ∈ Finset.range (s + 1),
      RNotes.Upstream.gaussianBinomial q k n *
        RNotes.Upstream.gaussianBinomial q (k - n) (s - n) *
        Chapter01.Entry_1_3_2.scaledFinitePoch a (-(b * c)) q n *
        b ^ (k - n) * c ^ (s - n) *
        q ^ (RNotesQseries.triangular n +
          backwardTriangular (s - n) + (n + 1) * (s - n))) =
      RNotes.Upstream.gaussianBinomial q k s * a ^ s *
        b ^ (k - s) * q ^ RNotesQseries.triangular s := by
  calc
    (∑ n ∈ Finset.range (s + 1),
      RNotes.Upstream.gaussianBinomial q k n *
        RNotes.Upstream.gaussianBinomial q (k - n) (s - n) *
        Chapter01.Entry_1_3_2.scaledFinitePoch a (-(b * c)) q n *
        b ^ (k - n) * c ^ (s - n) *
        q ^ (RNotesQseries.triangular n +
          backwardTriangular (s - n) + (n + 1) * (s - n))) =
      ∑ n ∈ Finset.range (s + 1),
        (RNotes.Upstream.gaussianBinomial q k s * b ^ (k - s) *
          q ^ RNotesQseries.triangular s) *
        (RNotes.Upstream.gaussianBinomial q s n *
          Chapter01.Entry_1_3_2.scaledFinitePoch a (-(b * c)) q n *
            (b * c) ^ (s - n)) := by
      apply Finset.sum_congr rfl
      intro n hnmem
      have hn : n ≤ s :=
        Nat.le_of_lt_succ (Finset.mem_range.mp hnmem)
      have hdegree : n + (s - n) = s := Nat.add_sub_of_le hn
      have hnested := gaussian_choose_nested q k n (s - n) (by omega)
      have htri :
          RNotesQseries.triangular n + backwardTriangular (s - n) +
              (n + 1) * (s - n) =
            RNotesQseries.triangular s := by
        simpa [hdegree] using triangular_add_backward n (s - n)
      have hsub : k - n = (k - s) + (s - n) := by omega
      have hpowers :
          b ^ (k - n) * c ^ (s - n) =
            b ^ (k - s) * (b * c) ^ (s - n) := by
        rw [hsub, pow_add, mul_pow]
        ring
      rw [hnested, hdegree, htri]
      calc
        RNotes.Upstream.gaussianBinomial q k s *
                RNotes.Upstream.gaussianBinomial q s n *
                Chapter01.Entry_1_3_2.scaledFinitePoch
                  a (-(b * c)) q n *
              b ^ (k - n) * c ^ (s - n) *
            q ^ RNotesQseries.triangular s =
          RNotes.Upstream.gaussianBinomial q k s *
                RNotes.Upstream.gaussianBinomial q s n *
                Chapter01.Entry_1_3_2.scaledFinitePoch
                  a (-(b * c)) q n *
              (b ^ (k - n) * c ^ (s - n)) *
            q ^ RNotesQseries.triangular s := by ring
        _ = RNotes.Upstream.gaussianBinomial q k s *
                RNotes.Upstream.gaussianBinomial q s n *
                Chapter01.Entry_1_3_2.scaledFinitePoch
                  a (-(b * c)) q n *
              (b ^ (k - s) * (b * c) ^ (s - n)) *
            q ^ RNotesQseries.triangular s := by rw [hpowers]
        _ = (RNotes.Upstream.gaussianBinomial q k s * b ^ (k - s) *
              q ^ RNotesQseries.triangular s) *
            (RNotes.Upstream.gaussianBinomial q s n *
              Chapter01.Entry_1_3_2.scaledFinitePoch
                a (-(b * c)) q n * (b * c) ^ (s - n)) := by ring
    _ = (RNotes.Upstream.gaussianBinomial q k s * b ^ (k - s) *
          q ^ RNotesQseries.triangular s) *
        (∑ n ∈ Finset.range (s + 1),
          RNotes.Upstream.gaussianBinomial q s n *
            Chapter01.Entry_1_3_2.scaledFinitePoch a (-(b * c)) q n *
              (b * c) ^ (s - n)) := by
      rw [Finset.mul_sum]
    _ = RNotes.Upstream.gaussianBinomial q k s * a ^ s *
          b ^ (k - s) * q ^ RNotesQseries.triangular s := by
      rw [homogeneous_terminating_qChu q a (b * c) s]
      ring

/-! ## The finite confluent Sears slice -/

/--
The denominator-free coefficient identity underlying Entry 2.2.3.  It is a
polynomial identity in all four parameters.  Thus it remains meaningful at
`q = 0`, at roots of unity, and when any of `a`, `b`, or `c` vanishes.

The right side first expands the shifted finite product.  Regrouping by total
degree turns each row into `entry_2_2_3_antidiagonal`; the remaining outer sum
is the finite q-binomial theorem from Entry 1.6.1.
-/
theorem finite_entry_2_2_3_slice (a b c q : ℂ) (k : ℕ) :
    Chapter01.Entry_1_3_2.scaledFinitePoch b (a * q) q k =
      ∑ n ∈ Finset.range (k + 1),
        RNotes.Upstream.gaussianBinomial q k n *
          Chapter01.Entry_1_3_2.scaledFinitePoch a (-(b * c)) q n *
          b ^ (k - n) * q ^ RNotesQseries.triangular n *
          RNotes.Upstream.finiteQPoch
            (-c * q ^ (n + 1)) q (k - n) := by
  symm
  calc
    (∑ n ∈ Finset.range (k + 1),
      RNotes.Upstream.gaussianBinomial q k n *
        Chapter01.Entry_1_3_2.scaledFinitePoch a (-(b * c)) q n *
        b ^ (k - n) * q ^ RNotesQseries.triangular n *
        RNotes.Upstream.finiteQPoch
          (-c * q ^ (n + 1)) q (k - n)) =
      ∑ n ∈ Finset.range (k + 1),
        ∑ r ∈ Finset.range (k - n + 1),
          RNotes.Upstream.gaussianBinomial q k n *
            RNotes.Upstream.gaussianBinomial q (k - n) r *
            Chapter01.Entry_1_3_2.scaledFinitePoch a (-(b * c)) q n *
            b ^ (k - n) * c ^ r *
            q ^ (RNotesQseries.triangular n +
              backwardTriangular r + (n + 1) * r) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [finiteQPoch_neg_qshift_expansion c q n (k - n)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      have hqpow :
          q ^ RNotesQseries.triangular n *
              q ^ (backwardTriangular r + (n + 1) * r) =
            q ^ (RNotesQseries.triangular n +
              backwardTriangular r + (n + 1) * r) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        RNotes.Upstream.gaussianBinomial q k n *
              Chapter01.Entry_1_3_2.scaledFinitePoch
                a (-(b * c)) q n *
              b ^ (k - n) * q ^ RNotesQseries.triangular n *
              (RNotes.Upstream.gaussianBinomial q (k - n) r * c ^ r *
                q ^ (backwardTriangular r + (n + 1) * r)) =
            RNotes.Upstream.gaussianBinomial q k n *
              RNotes.Upstream.gaussianBinomial q (k - n) r *
              Chapter01.Entry_1_3_2.scaledFinitePoch
                a (-(b * c)) q n *
              b ^ (k - n) * c ^ r *
              (q ^ RNotesQseries.triangular n *
                q ^ (backwardTriangular r + (n + 1) * r)) := by ring
        _ = RNotes.Upstream.gaussianBinomial q k n *
              RNotes.Upstream.gaussianBinomial q (k - n) r *
              Chapter01.Entry_1_3_2.scaledFinitePoch
                a (-(b * c)) q n *
              b ^ (k - n) * c ^ r *
              q ^ (RNotesQseries.triangular n +
                backwardTriangular r + (n + 1) * r) := by rw [hqpow]
    _ = ∑ s ∈ Finset.range (k + 1),
        ∑ n ∈ Finset.range (s + 1),
          RNotes.Upstream.gaussianBinomial q k n *
            RNotes.Upstream.gaussianBinomial q (k - n) (s - n) *
            Chapter01.Entry_1_3_2.scaledFinitePoch a (-(b * c)) q n *
            b ^ (k - n) * c ^ (s - n) *
            q ^ (RNotesQseries.triangular n +
              backwardTriangular (s - n) + (n + 1) * (s - n)) := by
      simpa using
        (sum_triangle_reindex k
          (fun n r =>
            RNotes.Upstream.gaussianBinomial q k n *
              RNotes.Upstream.gaussianBinomial q (k - n) r *
              Chapter01.Entry_1_3_2.scaledFinitePoch
                a (-(b * c)) q n *
              b ^ (k - n) * c ^ r *
              q ^ (RNotesQseries.triangular n +
                backwardTriangular r + (n + 1) * r)))
    _ = ∑ s ∈ Finset.range (k + 1),
        RNotes.Upstream.gaussianBinomial q k s * a ^ s *
          b ^ (k - s) * q ^ RNotesQseries.triangular s := by
      apply Finset.sum_congr rfl
      intro s hs
      exact entry_2_2_3_antidiagonal a b c q k s
        (Nat.le_of_lt_succ (Finset.mem_range.mp hs))
    _ = Chapter01.Entry_1_6_1.affineGaussianSum b (-(a * q)) q k := by
      rw [Chapter01.Entry_1_6_1.affineGaussianSum]
      apply Finset.sum_congr rfl
      intro s _
      have hsign :
          (-1 : ℂ) ^ s * (-(a * q)) ^ s = a ^ s * q ^ s := by
        rw [show -(a * q) = (-1 : ℂ) * a * q by ring,
          mul_pow, mul_pow]
        calc
          (-1 : ℂ) ^ s *
                ((-1 : ℂ) ^ s * a ^ s * q ^ s) =
              ((-1 : ℂ) ^ s * (-1 : ℂ) ^ s) *
                a ^ s * q ^ s := by ring
          _ = (((-1 : ℂ) * (-1 : ℂ)) ^ s) * a ^ s * q ^ s := by
            rw [← mul_pow]
          _ = a ^ s * q ^ s := by simp
      have hqpow :
          q ^ backwardTriangular s * q ^ s =
            q ^ RNotesQseries.triangular s := by
        rw [← pow_add,
          Chapter01.Entry_1_6_1.backwardTriangular_add]
      symm
      calc
        RNotes.Upstream.gaussianBinomial q k s *
              q ^ backwardTriangular s * (-1 : ℂ) ^ s *
              (-(a * q)) ^ s * b ^ (k - s) =
            RNotes.Upstream.gaussianBinomial q k s *
              q ^ backwardTriangular s *
              ((-1 : ℂ) ^ s * (-(a * q)) ^ s) *
              b ^ (k - s) := by ring
        _ = RNotes.Upstream.gaussianBinomial q k s *
              q ^ backwardTriangular s * (a ^ s * q ^ s) *
              b ^ (k - s) := by rw [hsign]
        _ = RNotes.Upstream.gaussianBinomial q k s * a ^ s *
              b ^ (k - s) *
              (q ^ backwardTriangular s * q ^ s) := by ring
        _ = RNotes.Upstream.gaussianBinomial q k s * a ^ s *
              b ^ (k - s) * q ^ RNotesQseries.triangular s := by
          rw [hqpow]
    _ = Chapter01.Entry_1_6_1.affinePochhammer b (-(a * q)) q k :=
      Chapter01.Entry_1_6_1.affineGaussianSum_eq b (-(a * q)) q k
    _ = Chapter01.Entry_1_3_2.scaledFinitePoch b (a * q) q k := by
      unfold Chapter01.Entry_1_6_1.affinePochhammer
        Chapter01.Entry_1_3_2.scaledFinitePoch
      apply Finset.prod_congr rfl
      intro j _
      ring

end RNotes.PartII.Chapter02.FiniteConfluentSears


