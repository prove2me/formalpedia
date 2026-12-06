-- Prove2me | Definitions.hex_20.hex_96.Def_RNotes_PartI_Chapter01_ThetaGaloisShift
-- name    : RNotes_PartI_Chapter01_ThetaGaloisShift
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:06:12.763469+00:00
-- url     : https://prove2.me/theorems/20967108-0b98-5712-afdb-e3c29619759f
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.ThetaGaloisShift
-- statement:
--   Support module `RNotes.PartI.Chapter01.ThetaGaloisShift` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.ThetaGaloisShift of the rnote repository at 163a232e.

import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The Galois (translation) shift for Ramanujan's `f(a,b)` — Lemma 1.2.1

Berndt's Lemma 1.2.1 (the "translation" law used throughout the proof of
Entry 1.2.2):

```text
f(a,b) = a^{n(n+1)/2} b^{n(n-1)/2} f(a(ab)^n, b(ab)^{-n})
```

for every integer `n`.  Substituting the bilateral index `m ↦ m + n` shifts
the quadratic exponents and leaves the whole bilateral sum unchanged, up to
the monomial prefactor.  The identity is purely algebraic (it holds as an
identity of formal Laurent series); the shifted arguments use `zpow`, so the
statement carries the regular-locus condition `(a · b) ≠ 0`.

This file develops the triangular-exponent arithmetic that underlies the
shift: the union of the six regular-locus `ring_nf` lemmas and the two
`Int.ediv`-cleared identities that pin down the divided exponents.
-/

namespace RNotes

open Filter Topology

noncomputable section

/-- The `n`-shift bijection on the bilateral index set of `f(a,b)`. -/
def thetaGaloisEquiv (n : ℤ) : ℤ ≃ ℤ where
  toFun m := m + n
  invFun m := m - n
  left_inv m := by dsimp; omega
  right_inv m := by dsimp; omega

/-- Clearing the denominator in the forward triangular exponent. -/
theorem two_mul_thetaForwardInteger (n : ℤ) :
    2 * thetaForwardInteger n = n * (n + 1) := by
  unfold thetaForwardInteger
  rw [mul_comm]
  exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)

/-- Clearing the denominator in the backward triangular exponent. -/
theorem two_mul_thetaBackwardInteger (n : ℤ) :
    2 * thetaBackwardInteger n = n * (n - 1) := by
  unfold thetaBackwardInteger
  rw [mul_comm]
  have hdiv : (2 : ℤ) ∣ n * (n - 1) := by
    convert Int.two_dvd_mul_add_one (n - 1) using 1
    ring
  exact Int.ediv_mul_cancel hdiv

/-- `T_f(m) − T_b(m) = m`: the two triangular exponents differ by the index. -/
theorem thetaForwardInteger_sub_backwardInteger (m : ℤ) :
    thetaForwardInteger m - thetaBackwardInteger m = m := by
  nlinarith [two_mul_thetaForwardInteger m, two_mul_thetaBackwardInteger m]

/-- Forward triangular exponent of a shifted index:
`T_f(m+n) = T_f(m) + m·n + T_f(n)`. -/
theorem thetaForwardInteger_add (m n : ℤ) :
    thetaForwardInteger (m + n) =
      thetaForwardInteger m + m * n + n * (n + 1) / 2 := by
  rw [show n * (n + 1) / 2 = thetaForwardInteger n by rfl]
  nlinarith [two_mul_thetaForwardInteger m, two_mul_thetaForwardInteger n,
    two_mul_thetaForwardInteger (m + n)]

/-- Backward triangular exponent of a shifted index:
`T_b(m+n) = T_b(m) + m·n + T_b(n)`. -/
theorem thetaBackwardInteger_add (m n : ℤ) :
    thetaBackwardInteger (m + n) =
      thetaBackwardInteger m + m * n + n * (n - 1) / 2 := by
  rw [show n * (n - 1) / 2 = thetaBackwardInteger n by rfl]
  nlinarith [two_mul_thetaBackwardInteger m, two_mul_thetaBackwardInteger n,
    two_mul_thetaBackwardInteger (m + n)]

/-- `a`-exponent balance in the termwise shift:
`(n+1)·T_f(m) − n·T_b(m) = T_f(m) + m·n`. -/
theorem thetaForward_shift_exponent (m n : ℤ) :
    (n + 1) * thetaForwardInteger m - n * thetaBackwardInteger m =
      thetaForwardInteger m + m * n := by
  calc
    (n + 1) * thetaForwardInteger m - n * thetaBackwardInteger m
        = thetaForwardInteger m + n * (thetaForwardInteger m - thetaBackwardInteger m) := by
          ring
    _ = thetaForwardInteger m + n * m := by
          rw [thetaForwardInteger_sub_backwardInteger m]
    _ = thetaForwardInteger m + m * n := by
          ring

/-- `b`-exponent balance in the termwise shift:
`n·T_f(m) + (1−n)·T_b(m) = T_b(m) + m·n`. -/
theorem thetaBackward_shift_exponent (m n : ℤ) :
    n * thetaForwardInteger m + (1 - n) * thetaBackwardInteger m =
      thetaBackwardInteger m + m * n := by
  calc
    n * thetaForwardInteger m + (1 - n) * thetaBackwardInteger m
        = thetaBackwardInteger m + n * (thetaForwardInteger m - thetaBackwardInteger m) := by
          ring
    _ = thetaBackwardInteger m + n * m := by
          rw [thetaForwardInteger_sub_backwardInteger m]
    _ = thetaBackwardInteger m + m * n := by
          ring

/-! ## The translation shift (Lemma 1.2.1) — termwise and summed forms -/

/-- `a^T_f(n)` and `b^T_b(n)` are genuine (nonnegative) powers even for
negative `n`, because the two triangular exponents are always nonnegative. -/
lemma galois_prefactor_forward_ge (n : ℤ) : 0 ≤ thetaForwardInteger n :=
  thetaForwardInteger_nonneg n

lemma galois_prefactor_backward_ge (n : ℤ) : 0 ≤ thetaBackwardInteger n :=
  thetaBackwardInteger_nonneg n

/-- Termwise translation identity underlying Lemma 1.2.1.  With
`A = a·(ab)^n` and `B = b·(ab)^(-n)` (z-powers), the prefactor
`a^T_f(n) b^T_b(n)` moves the bilateral term at index `m` back to index
`m + n`:

```text
a^{T_f(n)} b^{T_b(n)} · f(A,B)_m = f(a,b)_{m+n}.
```

The proof expands both `f(A,B)_m` and `f(a,b)_{m+n}` as products of integer
(z-)powers and collapses exponents with `T_f(m+n)=T_f(m)+T_f(n)+mn`,
`T_b(m+n)=T_b(m)+T_b(n)+mn`, and `T_f(m)-T_b(m)=m`.  The `a·b ≠ 0` hypothesis
is the regular locus needed for the z-powers of the shifted arguments. -/
theorem ramanujanThetaTerm_galois_shift (a b : ℂ) (n m : ℤ) (hab : a * b ≠ 0) :
    a ^ thetaForwardExponent n * b ^ thetaBackwardExponent n *
        ramanujanThetaTerm (a * (a * b) ^ n) (b * (a * b) ^ (-n)) m =
      ramanujanThetaTerm a b (m + n) := by
  have ha : a ≠ 0 := (mul_ne_zero_iff.mp hab).1
  have hb : b ≠ 0 := (mul_ne_zero_iff.mp hab).2
  unfold ramanujanThetaTerm
  -- Convert every Nat power into an integer z-power (prefactor, shifted args,
  -- and right-hand side), one occurrence at a time.
  rw [show a ^ thetaForwardExponent n = a ^ (thetaForwardInteger n : ℤ) by
    rw [← zpow_natCast, thetaForwardExponent_cast]]
  rw [show b ^ thetaBackwardExponent n = b ^ (thetaBackwardInteger n : ℤ) by
    rw [← zpow_natCast, thetaBackwardExponent_cast]]
  rw [show (a * (a * b) ^ n) ^ thetaForwardExponent m =
        (a * (a * b) ^ n) ^ (thetaForwardInteger m : ℤ) by
    rw [← zpow_natCast, thetaForwardExponent_cast]]
  rw [show (b * (a * b) ^ (-n)) ^ thetaBackwardExponent m =
        (b * (a * b) ^ (-n)) ^ (thetaBackwardInteger m : ℤ) by
    rw [← zpow_natCast, thetaBackwardExponent_cast]]
  rw [show a ^ thetaForwardExponent (m + n) =
        a ^ (thetaForwardInteger (m + n) : ℤ) by
    rw [← zpow_natCast, thetaForwardExponent_cast]]
  rw [show b ^ thetaBackwardExponent (m + n) =
        b ^ (thetaBackwardInteger (m + n) : ℤ) by
    rw [← zpow_natCast, thetaBackwardExponent_cast]]
  -- Split the monomial bases of the shifted bilateral term, then expand each
  -- (ab)^{t} into a^{t}·b^{t} so that like bases can be collected termwise.
  rw [show (a * (a * b) ^ n) ^ (thetaForwardInteger m : ℤ) =
        a ^ (thetaForwardInteger m : ℤ) * (a * b) ^ (n * thetaForwardInteger m) by
    rw [mul_zpow, zpow_mul]]
  rw [show (b * (a * b) ^ (-n)) ^ (thetaBackwardInteger m : ℤ) =
        b ^ (thetaBackwardInteger m : ℤ) * (a * b) ^ (-(n) * thetaBackwardInteger m) by
    rw [mul_zpow, zpow_mul, zpow_neg]]
  calc
    a ^ thetaForwardInteger n * b ^ thetaBackwardInteger n *
        (a ^ thetaForwardInteger m * (a * b) ^ (n * thetaForwardInteger m) *
          (b ^ thetaBackwardInteger m * (a * b) ^ (-(n) * thetaBackwardInteger m)))
        = a ^ (n * thetaForwardInteger m - n * thetaBackwardInteger m +
              thetaForwardInteger m + thetaForwardInteger n) *
          b ^ (n * thetaForwardInteger m - n * thetaBackwardInteger m +
              thetaBackwardInteger m + thetaBackwardInteger n) := by
          rw [mul_zpow, mul_zpow]
          -- Regroup the (nested) product so the four a-powers and four
          -- b-powers are adjacent, then collapse each base with zpow_add₀.
          calc
            a ^ thetaForwardInteger n * b ^ thetaBackwardInteger n *
                (a ^ thetaForwardInteger m *
                  (a ^ (n * thetaForwardInteger m) * b ^ (n * thetaForwardInteger m)) *
                  (b ^ thetaBackwardInteger m *
                    (a ^ (-n * thetaBackwardInteger m) * b ^ (-n * thetaBackwardInteger m))))
              = (a ^ thetaForwardInteger n * a ^ thetaForwardInteger m *
                  a ^ (n * thetaForwardInteger m) * a ^ (-(n * thetaBackwardInteger m))) *
                (b ^ thetaBackwardInteger n * b ^ thetaBackwardInteger m *
                  b ^ (n * thetaForwardInteger m) * b ^ (-(n * thetaBackwardInteger m))) := by
                ring
            _ = a ^ (n * thetaForwardInteger m - n * thetaBackwardInteger m +
                      thetaForwardInteger m + thetaForwardInteger n) *
                b ^ (n * thetaForwardInteger m - n * thetaBackwardInteger m +
                      thetaBackwardInteger m + thetaBackwardInteger n) := by
                rw [← zpow_add₀ ha, ← zpow_add₀ ha, ← zpow_add₀ ha]
                rw [← zpow_add₀ hb, ← zpow_add₀ hb, ← zpow_add₀ hb]
                ring
    _ = a ^ (thetaForwardInteger m + thetaForwardInteger n + m * n) *
          b ^ (thetaBackwardInteger m + thetaBackwardInteger n + m * n) := by
          congr 1
          · rw [show n * thetaForwardInteger m - n * thetaBackwardInteger m =
                  n * (thetaForwardInteger m - thetaBackwardInteger m) by ring,
              thetaForwardInteger_sub_backwardInteger m]
            ring
          · rw [show n * thetaForwardInteger m - n * thetaBackwardInteger m =
                  n * (thetaForwardInteger m - thetaBackwardInteger m) by ring,
              thetaForwardInteger_sub_backwardInteger m]
            ring
    _ = a ^ thetaForwardInteger (m + n) * b ^ thetaBackwardInteger (m + n) := by
          congr 1
          · rw [thetaForwardInteger_add m n]
            rw [show n * (n + 1) / 2 = thetaForwardInteger n by rfl]
            ring
          · rw [thetaBackwardInteger_add m n]
            rw [show n * (n - 1) / 2 = thetaBackwardInteger n by rfl]
            ring

/-- Lemma 1.2.1: the Galois (translation) shift of Ramanujan's `f(a,b)`.

```text
f(a,b) = a^{T_f(n)} b^{T_b(n)} f(a(ab)^n, b(ab)^{-n})
```

for every integer `n`, with `(ab)^n` a z-power (regular locus `a·b ≠ 0`).  The
statement is an identity of bilateral summations: substituting the index
`m ↦ m + n` (a bijection of `ℤ`) and pulling the constant prefactor out of the
`tsum` reproduces the whole sum up to the monomial prefactor.  Summability is
unconditional here because `tsum` reindexes by any equivalence of `ℤ` and
every constant-factor extraction holds without extra hypotheses. -/
theorem ramanujanTheta_galois_shift (a b : ℂ) (n : ℤ) (hab : a * b ≠ 0) :
    ramanujanTheta a b =
      a ^ thetaForwardExponent n * b ^ thetaBackwardExponent n *
        ramanujanTheta (a * (a * b) ^ n) (b * (a * b) ^ (-n)) := by
  let A : ℂ := a * (a * b) ^ n
  let B : ℂ := b * (a * b) ^ (-n)
  let pref : ℂ := a ^ thetaForwardExponent n * b ^ thetaBackwardExponent n
  have hterm (m : ℤ) : pref * ramanujanThetaTerm A B m = ramanujanThetaTerm a b (m + n) := by
    dsimp [pref, A, B]
    exact ramanujanThetaTerm_galois_shift a b n m hab
  -- Index reindex m ↦ m+n is a bijection of ℤ.
  have hreindex :
      (∑' m : ℤ, ramanujanThetaTerm a b (m + n)) = ramanujanTheta a b := by
    unfold ramanujanTheta
    rw [← (thetaGaloisEquiv n).tsum_eq (ramanujanThetaTerm a b)]
    rfl
  calc
    ramanujanTheta a b = ∑' m : ℤ, ramanujanThetaTerm a b (m + n) := hreindex.symm
    _ = ∑' m : ℤ, pref * ramanujanThetaTerm A B m := by
      apply tsum_congr
      intro m
      rw [hterm m]
    _ = pref * ∑' m : ℤ, ramanujanThetaTerm A B m := by
      rw [tsum_mul_left]
    _ = pref * ramanujanTheta A B := by rfl
    _ = a ^ thetaForwardExponent n * b ^ thetaBackwardExponent n *
          ramanujanTheta (a * (a * b) ^ n) (b * (a * b) ^ (-n)) := by
      dsimp [A, B, pref]

end

end RNotes


