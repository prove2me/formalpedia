-- Prove2me | Definitions.hex_33.hex_52.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Bailey
-- name    : RNotes_PartII_Chapter04_Entry_4_3_1_Bailey
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:14:12.987578+00:00
-- url     : https://prove2.me/theorems/3352e154-7c50-5f6b-802f-ac6d472f155d
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_1_Bailey
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_1_Bailey` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 23 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_1_Bailey of the rnote repository at 10f18208.

import Definitions.hex_a6.hex_3b.Def_RNotes_PartII_Chapter04_Entry_4_3_1
import Definitions.hex_6b.hex_fb.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Finite

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 4.3.1: ordinary Bailey relation on the all-step locus

The denominator-free finite identity is proved in `Entry_4_3_1_Finite`.
This file recovers the ordinary quotient Bailey relation only on the finite
nonvanishing locus where those quotients have their usual meaning.

`entry431Alpha` and its parity lemmas are defined in `Entry_4_3_1`; they are
intentionally not duplicated here.

The extra hypothesis on every `(a*q^2;q)_n` is temporary proof-locus
regularity. It is stronger than the genuine even exclusions in
`correctedDomain` and is intended to be removed later by parameter
continuation. No hypothesis `q ≠ 0`, no parameter `b`, and no infinite
q-Pochhammer product occurs in this finite quotient layer.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_1

open RNotes

noncomputable section

/-! ## Half-indexed even kernel -/

/-- Denominator of the half-indexed even Bailey kernel. -/
private noncomputable def entry431EvenKernelDenominator
    (a q : ℂ) (N j : ℕ) : ℂ :=
  Upstream.finiteQPoch (q ^ 2) (q ^ 2) j *
    Upstream.finiteQPoch q q (N - 2 * j) *
    Upstream.finiteQPoch (a * q ^ 2) q (N + 2 * j)

private noncomputable def entry431EvenKernelTerm
    (a q : ℂ) (N j : ℕ) : ℂ :=
  entry431EvenAlphaNumerator a q j /
    entry431EvenKernelDenominator a q N j

private noncomputable def entry431EvenKernelSum
    (a q : ℂ) (N M : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (M + 1), entry431EvenKernelTerm a q N j

/-- Common finite product which clears every denominator in one parity row. -/
private noncomputable def entry431Common
    (a q : ℂ) (N M : ℕ) : ℂ :=
  Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
    Upstream.finiteQPoch q q N *
    Upstream.finiteQPoch (a * q ^ 2) q (N + 2 * M)

/-! ### Polynomial completion identities -/

/-- Complete the even Euler prefix in the alpha coefficient. -/
private theorem entry431_alphaEulerTail_complete
    (q : ℂ) (M j : ℕ) (hj : j ≤ M) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) j *
        alphaEulerTail q M j =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) M := by
  unfold alphaEulerTail
  have h := finiteQPoch_add (q ^ 2) (q ^ 2) j (M - j)
  rw [Nat.add_sub_of_le hj] at h
  simpa only [pow_succ'] using h.symm

/-- Complete the ordinary Euler prefix in the Bailey kernel. -/
private theorem entry431_baileyQTail_complete
    (q : ℂ) (N j : ℕ) (hNj : 2 * j ≤ N) :
    Upstream.finiteQPoch q q (N - 2 * j) *
        baileyQTail q N j =
      Upstream.finiteQPoch q q N := by
  unfold baileyQTail
  have h := finiteQPoch_add q q (N - 2 * j) (2 * j)
  rw [Nat.sub_add_cancel hNj] at h
  simpa only [pow_succ'] using h.symm

/-- Complete the ordinary base-q `a` prefix in the Bailey kernel. -/
private theorem entry431_baileyATail_complete
    (a q : ℂ) (N M j : ℕ) (hj : j ≤ M) :
    Upstream.finiteQPoch (a * q ^ 2) q (N + 2 * j) *
        baileyATail a q N M j =
      Upstream.finiteQPoch (a * q ^ 2) q (N + 2 * M) := by
  unfold baileyATail
  have h := finiteQPoch_add
    (a * q ^ 2) q (N + 2 * j) (2 * (M - j))
  have hlen :
      N + 2 * j + 2 * (M - j) = N + 2 * M := by
    omega
  rw [hlen] at h
  exact h.symm

/-- The entire term-level content before any denominator is cancelled. -/
private theorem entry431_clearedTerm_mul_kernelDenominator
    (a q : ℂ) (N M j : ℕ) (hj : j ≤ M) (hNj : 2 * j ≤ N) :
    clearedBaileyTerm a q N M j *
        entry431EvenKernelDenominator a q N j =
      entry431Common a q N M *
        entry431EvenAlphaNumerator a q j := by
  have hR := entry431_alphaEulerTail_complete q M j hj
  have hQ := entry431_baileyQTail_complete q N j hNj
  have hA := entry431_baileyATail_complete a q N M j hj
  unfold clearedBaileyTerm entry431EvenKernelDenominator entry431Common
  calc
    entry431EvenAlphaNumerator a q j * alphaEulerTail q M j *
          baileyQTail q N j * baileyATail a q N M j *
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) j *
            Upstream.finiteQPoch q q (N - 2 * j) *
            Upstream.finiteQPoch (a * q ^ 2) q (N + 2 * j)) =
        entry431EvenAlphaNumerator a q j *
          ((Upstream.finiteQPoch (q ^ 2) (q ^ 2) j *
              alphaEulerTail q M j) *
            (Upstream.finiteQPoch q q (N - 2 * j) *
              baileyQTail q N j) *
            (Upstream.finiteQPoch (a * q ^ 2) q (N + 2 * j) *
              baileyATail a q N M j)) := by
      ring
    _ = entry431EvenAlphaNumerator a q j *
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
            Upstream.finiteQPoch q q N *
            Upstream.finiteQPoch (a * q ^ 2) q (N + 2 * M)) := by
      rw [hR, hQ, hA]
    _ = (Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
          Upstream.finiteQPoch q q N *
          Upstream.finiteQPoch (a * q ^ 2) q (N + 2 * M)) *
        entry431EvenAlphaNumerator a q j := by
      ring

/-! ### Quotient recovery on the temporary finite regular locus -/

/-- One `div_eq_iff` converts the polynomial term identity into the ordinary
quotient summand identity. -/
private theorem entry431_common_mul_evenKernelTerm_eq_cleared
    (a q : ℂ) (N M j : ℕ) (hj : j ≤ M) (hNj : 2 * j ≤ N)
    (hR : Upstream.finiteQPoch (q ^ 2) (q ^ 2) j ≠ 0)
    (hQ : Upstream.finiteQPoch q q (N - 2 * j) ≠ 0)
    (hA : Upstream.finiteQPoch (a * q ^ 2) q (N + 2 * j) ≠ 0) :
    entry431Common a q N M * entry431EvenKernelTerm a q N j =
      clearedBaileyTerm a q N M j := by
  have hD : entry431EvenKernelDenominator a q N j ≠ 0 := by
    unfold entry431EvenKernelDenominator
    exact mul_ne_zero (mul_ne_zero hR hQ) hA
  have hpoly :=
    entry431_clearedTerm_mul_kernelDenominator a q N M j hj hNj
  unfold entry431EvenKernelTerm
  calc
    entry431Common a q N M *
          (entry431EvenAlphaNumerator a q j /
            entry431EvenKernelDenominator a q N j) =
        (entry431Common a q N M *
          entry431EvenAlphaNumerator a q j) /
            entry431EvenKernelDenominator a q N j := by
      simp only [div_eq_mul_inv]
      ring
    _ = clearedBaileyTerm a q N M j := by
      apply (div_eq_iff hD).2
      exact hpoly.symm

/-- Sum the termwise quotient recovery. The bound `2*M ≤ N` is exactly what
ensures every displayed half-index `j ≤ M` lies inside the outer Bailey row. -/
private theorem entry431_common_mul_evenKernelSum_eq_cleared
    (a q : ℂ) (N M : ℕ) (hMN : 2 * M ≤ N)
    (hq2 : ∀ n : ℕ,
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) n ≠ 0)
    (hq : ∀ n : ℕ, Upstream.finiteQPoch q q n ≠ 0)
    (ha : ∀ n : ℕ,
      Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    entry431Common a q N M * entry431EvenKernelSum a q N M =
      clearedBaileySum a q N M := by
  unfold entry431EvenKernelSum clearedBaileySum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjM : j ≤ M := by
    have hjlt := Finset.mem_range.mp hj
    omega
  have hNj : 2 * j ≤ N := by
    omega
  exact entry431_common_mul_evenKernelTerm_eq_cleared
    a q N M j hjM hNj
      (hq2 j) (hq (N - 2 * j)) (ha (N + 2 * j))

/-! ## Common beta normalization -/

/-- Odd-length companion to `finiteQPoch_even_odd`. -/
private theorem entry431_finiteQPoch_even_odd_succ
    (x q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch x q (2 * n + 1) =
      Upstream.finiteQPoch x (q ^ 2) (n + 1) *
        Upstream.finiteQPoch (x * q) (q ^ 2) n := by
  rw [Upstream.finiteQPoch_succ x q (2 * n),
    finiteQPoch_even_odd x q n,
    Upstream.finiteQPoch_succ x (q ^ 2) n]
  have hpow : q ^ (2 * n) = (q ^ 2) ^ n := by
    rw [pow_mul]
  rw [hpow]
  ring

private theorem entry431_aTotal_even (a q : ℂ) (M : ℕ) :
    Upstream.finiteQPoch (a * q ^ 2) q (2 * M + 2 * M) =
      Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) (2 * M) *
        Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M) := by
  have h := finiteQPoch_even_odd (a * q ^ 2) q (2 * M)
  have hlen : 2 * (2 * M) = 2 * M + 2 * M := by
    omega
  have hshift : (a * q ^ 2) * q = a * q ^ 3 := by
    ring
  rw [hlen, hshift] at h
  exact h

private theorem entry431_aTotal_odd (a q : ℂ) (M : ℕ) :
    Upstream.finiteQPoch (a * q ^ 2) q ((2 * M + 1) + 2 * M) =
      Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) (2 * M + 1) *
        Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M) := by
  have h := entry431_finiteQPoch_even_odd_succ
    (a * q ^ 2) q (2 * M)
  have hlen : 2 * (2 * M) + 1 = (2 * M + 1) + 2 * M := by
    omega
  have hshift : (a * q ^ 2) * q = a * q ^ 3 := by
    ring
  rw [hlen, hshift] at h
  exact h

/-- Generic common-factor normalization of the desired beta value. The
parity dependence has been reduced to the single finite-product equality
`hATotal`. -/
private theorem entry431_common_mul_beta
    (a q : ℂ) (N M : ℕ)
    (hqN : Upstream.finiteQPoch q q N ≠ 0)
    (haN : Upstream.finiteQPoch
      (a * q ^ 2) (q ^ 2) N ≠ 0)
    (hATotal :
      Upstream.finiteQPoch (a * q ^ 2) q (N + 2 * M) =
        Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) N *
          Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M)) :
    entry431Common a q N M *
        (1 /
          (Upstream.finiteQPoch q q N *
            Upstream.finiteQPoch
              (a * q ^ 2) (q ^ 2) N)) =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
        Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M) := by
  have hD :
      Upstream.finiteQPoch q q N *
          Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) N ≠ 0 :=
    mul_ne_zero hqN haN
  calc
    entry431Common a q N M *
          (1 /
            (Upstream.finiteQPoch q q N *
              Upstream.finiteQPoch
                (a * q ^ 2) (q ^ 2) N)) =
        entry431Common a q N M /
          (Upstream.finiteQPoch q q N *
            Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) N) := by
      simp only [div_eq_mul_inv, one_mul]
    _ = Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
          Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M) := by
      apply (div_eq_iff hD).2
      unfold entry431Common
      rw [hATotal]
      ring

/-- Recover the half-indexed ordinary Bailey relation from a cleared identity
and the corresponding common `a`-product factorization. -/
private theorem entry431_evenKernel_relation
    (a q : ℂ) (N M : ℕ) (hMN : 2 * M ≤ N)
    (hq2 : ∀ n : ℕ,
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) n ≠ 0)
    (hq : ∀ n : ℕ, Upstream.finiteQPoch q q n ≠ 0)
    (haAll : ∀ n : ℕ,
      Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0)
    (haEven : ∀ n : ℕ,
      Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n ≠ 0)
    (hcleared :
      clearedBaileySum a q N M =
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
          Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M))
    (hATotal :
      Upstream.finiteQPoch (a * q ^ 2) q (N + 2 * M) =
        Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) N *
          Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M)) :
    entry431EvenKernelSum a q N M =
      1 /
        (Upstream.finiteQPoch q q N *
          Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) N) := by
  have hC : entry431Common a q N M ≠ 0 := by
    unfold entry431Common
    exact mul_ne_zero
      (mul_ne_zero (hq2 M) (hq N))
      (haAll (N + 2 * M))
  apply mul_left_cancel₀ hC
  calc
    entry431Common a q N M * entry431EvenKernelSum a q N M =
        clearedBaileySum a q N M :=
      entry431_common_mul_evenKernelSum_eq_cleared
        a q N M hMN hq2 hq haAll
    _ = Upstream.finiteQPoch (q ^ 2) (q ^ 2) M *
          Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) (2 * M) :=
      hcleared
    _ = entry431Common a q N M *
          (1 /
            (Upstream.finiteQPoch q q N *
              Upstream.finiteQPoch
                (a * q ^ 2) (q ^ 2) N)) :=
      (entry431_common_mul_beta
        a q N M (hq N) (haEven N) hATotal).symm

/-! ## Restore the odd zero coefficients -/

private noncomputable def entry431FullKernelTerm
    (a q : ℂ) (N k : ℕ) : ℂ :=
  entry431Alpha a q k /
    (Upstream.finiteQPoch q q (N - k) *
      Upstream.finiteQPoch (a * q ^ 2) q (N + k))

private theorem entry431FullKernelTerm_even
    (a q : ℂ) (N j : ℕ) :
    entry431FullKernelTerm a q N (2 * j) =
      entry431EvenKernelTerm a q N j := by
  unfold entry431FullKernelTerm entry431EvenKernelTerm
  rw [entry431Alpha_even, div_div]
  unfold entry431EvenKernelDenominator
  congr 1
  ring

@[simp] private theorem entry431FullKernelTerm_odd
    (a q : ℂ) (N j : ℕ) :
    entry431FullKernelTerm a q N (2 * j + 1) = 0 := by
  unfold entry431FullKernelTerm
  rw [entry431Alpha_odd]
  simp

/-- A range ending at an even index contains only the displayed even terms
when all odd terms vanish. -/
private theorem entry431_sum_range_even_indices
    (f : ℕ → ℂ) (hodd : ∀ j : ℕ, f (2 * j + 1) = 0) (M : ℕ) :
    (∑ k ∈ Finset.range (2 * M + 1), f k) =
      ∑ j ∈ Finset.range (M + 1), f (2 * j) := by
  induction M with
  | zero =>
      simp
  | succ M ih =>
      have hlen :
          2 * (M + 1) + 1 = (2 * M + 1) + 2 := by
        omega
      have htail :
          (∑ t ∈ Finset.range 2, f ((2 * M + 1) + t)) =
            f (2 * (M + 1)) := by
        calc
          (∑ t ∈ Finset.range 2, f ((2 * M + 1) + t)) =
              f (2 * M + 1) + f ((2 * M + 1) + 1) := by
            norm_num [Finset.sum_range_succ]
          _ = f ((2 * M + 1) + 1) := by
            rw [hodd M, zero_add]
          _ = f (2 * (M + 1)) := by
            congr 1
      calc
        (∑ k ∈ Finset.range (2 * (M + 1) + 1), f k) =
            (∑ k ∈ Finset.range (2 * M + 1), f k) +
              ∑ t ∈ Finset.range 2, f ((2 * M + 1) + t) := by
          rw [hlen]
          exact Finset.sum_range_add f (2 * M + 1) 2
        _ = (∑ j ∈ Finset.range (M + 1), f (2 * j)) +
              f (2 * (M + 1)) := by
          rw [ih, htail]
        _ = ∑ j ∈ Finset.range ((M + 1) + 1), f (2 * j) := by
          simpa using
            (Finset.sum_range_succ
              (fun j : ℕ => f (2 * j)) (M + 1)).symm

/-- Appending the next odd endpoint does not change the sum. -/
private theorem entry431_sum_range_even_indices_odd
    (f : ℕ → ℂ) (hodd : ∀ j : ℕ, f (2 * j + 1) = 0) (M : ℕ) :
    (∑ k ∈ Finset.range ((2 * M + 1) + 1), f k) =
      ∑ j ∈ Finset.range (M + 1), f (2 * j) := by
  calc
    (∑ k ∈ Finset.range ((2 * M + 1) + 1), f k) =
        (∑ k ∈ Finset.range (2 * M + 1), f k) +
          f (2 * M + 1) := by
      exact Finset.sum_range_succ f (2 * M + 1)
    _ = (∑ k ∈ Finset.range (2 * M + 1), f k) + 0 := by
      rw [hodd M]
    _ = ∑ j ∈ Finset.range (M + 1), f (2 * j) := by
      rw [add_zero, entry431_sum_range_even_indices f hodd M]

private theorem entry431_fullKernelSum_even
    (a q : ℂ) (N M : ℕ) :
    (∑ k ∈ Finset.range (2 * M + 1),
        entry431FullKernelTerm a q N k) =
      entry431EvenKernelSum a q N M := by
  calc
    (∑ k ∈ Finset.range (2 * M + 1),
        entry431FullKernelTerm a q N k) =
        ∑ j ∈ Finset.range (M + 1),
          entry431FullKernelTerm a q N (2 * j) := by
      exact entry431_sum_range_even_indices
        (fun k => entry431FullKernelTerm a q N k)
        (fun j => entry431FullKernelTerm_odd a q N j) M
    _ = entry431EvenKernelSum a q N M := by
      unfold entry431EvenKernelSum
      apply Finset.sum_congr rfl
      intro j _hj
      exact entry431FullKernelTerm_even a q N j

private theorem entry431_fullKernelSum_odd
    (a q : ℂ) (N M : ℕ) :
    (∑ k ∈ Finset.range ((2 * M + 1) + 1),
        entry431FullKernelTerm a q N k) =
      entry431EvenKernelSum a q N M := by
  calc
    (∑ k ∈ Finset.range ((2 * M + 1) + 1),
        entry431FullKernelTerm a q N k) =
        ∑ j ∈ Finset.range (M + 1),
          entry431FullKernelTerm a q N (2 * j) := by
      exact entry431_sum_range_even_indices_odd
        (fun k => entry431FullKernelTerm a q N k)
        (fun j => entry431FullKernelTerm_odd a q N j) M
    _ = entry431EvenKernelSum a q N M := by
      unfold entry431EvenKernelSum
      apply Finset.sum_congr rfl
      intro j _hj
      exact entry431FullKernelTerm_even a q N j

/-! ## Public arbitrary-N Bailey relation -/

/-- The Entry 4.3.1 Bailey relation for every outer index `N`, on the
temporary all-step finite regular locus.

The Bailey parameter is `A = a*q`, hence the ordinary base-q kernel contains
`(a*q^2;q)_(N+k)`. `haAll` is proof-only regularity and is not part of the
corrected source domain. -/
theorem entry431_bailey_relation
    (a q : ℂ) (N : ℕ)
    (hq : chapterDomain q)
    (haAll : ∀ n : ℕ,
      Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    (∑ k ∈ Finset.range (N + 1),
        entry431Alpha a q k /
          (Upstream.finiteQPoch q q (N - k) *
            Upstream.finiteQPoch (a * q ^ 2) q (N + k))) =
      1 /
        (Upstream.finiteQPoch q q N *
          Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) N) := by
  have hqNorm : ‖q‖ < 1 := hq
  have hqEuler :
      ∀ n : ℕ, Upstream.finiteQPoch q q n ≠ 0 := by
    intro n
    exact finiteEulerPochhammer_ne_zero q hqNorm n
  have hq2Euler :
      ∀ n : ℕ,
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) n ≠ 0 := by
    intro n
    exact finiteEulerPochhammer_ne_zero
      (q ^ 2) (norm_sq_lt_one q hqNorm) n
  have haEven :
      ∀ n : ℕ,
        Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n ≠ 0 := by
    intro n hn
    have hfull := haAll (2 * n)
    apply hfull
    rw [finiteQPoch_even_odd, hn, zero_mul]
  change (∑ k ∈ Finset.range (N + 1),
      entry431FullKernelTerm a q N k) = _
  rcases Nat.even_or_odd' N with ⟨M, hN | hN⟩
  · rw [hN]
    calc
      (∑ k ∈ Finset.range (2 * M + 1),
          entry431FullKernelTerm a q (2 * M) k) =
          entry431EvenKernelSum a q (2 * M) M :=
        entry431_fullKernelSum_even a q (2 * M) M
      _ = 1 /
          (Upstream.finiteQPoch q q (2 * M) *
            Upstream.finiteQPoch
              (a * q ^ 2) (q ^ 2) (2 * M)) := by
        exact entry431_evenKernel_relation
          a q (2 * M) M (by omega)
          hq2Euler hqEuler haAll haEven
          (clearedBailey_even a q M)
          (entry431_aTotal_even a q M)
  · rw [hN]
    calc
      (∑ k ∈ Finset.range ((2 * M + 1) + 1),
          entry431FullKernelTerm a q (2 * M + 1) k) =
          entry431EvenKernelSum a q (2 * M + 1) M :=
        entry431_fullKernelSum_odd a q (2 * M + 1) M
      _ = 1 /
          (Upstream.finiteQPoch q q (2 * M + 1) *
            Upstream.finiteQPoch
              (a * q ^ 2) (q ^ 2) (2 * M + 1)) := by
        exact entry431_evenKernel_relation
          a q (2 * M + 1) M (by omega)
          hq2Euler hqEuler haAll haEven
          (clearedBailey_odd a q M)
          (entry431_aTotal_odd a q M)

end

end RNotes.PartII.Chapter04.Entry_4_3_1


