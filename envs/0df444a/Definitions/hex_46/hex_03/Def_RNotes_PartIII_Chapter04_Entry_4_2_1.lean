-- Prove2me | Definitions.hex_46.hex_03.Def_RNotes_PartIII_Chapter04_Entry_4_2_1
-- name    : RNotes_PartIII_Chapter04_Entry_4_2_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:43:18.619538+00:00
-- url     : https://prove2.me/theorems/460308ac-ae36-5af8-a0c0-3d0b0f2cc5f0
-- title:
--   Lost Notebook formalization support module PartIII.Chapter04.Entry_4_2_1
-- statement:
--   Support module `RNotes.PartIII.Chapter04.Entry_4_2_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter04.Entry_4_2_1 of the rnote repository at 10f18208.

import Definitions.hex_6a.hex_f0.Def_RNotes_PartIII_Basic_QSeries
import Definitions.hex_5f.hex_14.Def_RNotesQseries_Chapter19_JacobiTripleSignChar
import Definitions.hex_f0.hex_63.Def_RNotesQseries_Pending_JacobiCubeAnalyticToFormal
import Definitions.hex_78.hex_3c.Def_RNotesQseries_Chapter03
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 4.2.1

Ramanujan's double Lambert series identity.

Formula (4.2.4):
(q;q)_∞² / ((aq;q)_∞(q/a;q)_∞) = 1 - Σ_{m=0}^∞ Σ_{n=0}^∞ (-1)^(m+1) q^((m+1)(m+2)/2 + (m+1)n) (a^(n+1) + a^(-(n+1)) - a^n - a^(-n))
-/

namespace RNotes.PartIII.Chapter04.Entry_4_2_1

open scoped BigOperators
open RNotes.PartIII.Basic.QSeries

/-- Ramanujan Entry 4.2.1 left hand side.

(q;q)_∞² / ((aq;q)_∞(q/a;q)_∞)
-/
noncomputable def entry421LHS (a q : ℂ) : ℂ :=
  qPochhammerInf q q ^ 2 /
    (qPochhammerInf (a*q) q * qPochhammerInf (q/a) q)

/-- a_n = a^n + a^(-n). -/
noncomputable def aCoeff (a : ℂ) (n : ℕ) : ℂ :=
  a ^ n + a⁻¹ ^ n

/-- Double Lambert expansion in Entry 4.2.1.

The sum starts at m=1, as in the book statement (4.2.4).
-/
noncomputable def entry421RHS (a q : ℂ) : ℂ :=
  1 - ∑' m : ℕ,
    ∑' n : ℕ,
      (-1 : ℂ)^(m+1) * q ^ ((m+1)*(m+2)/2 + (m+1)*n) *
        (aCoeff a (n+1) - aCoeff a n)

/-! ### Helper lemmas for Jacobi triple product expansion

The Jacobi triple product identity states:
∏_{n=1}^∞ (1 - q^n)(1 + zq^{n-1/2})(1 + z^{-1}q^{n-1/2}) = Σ_{n=-∞}^∞ z^n q^{n(n-1)/2}

In our context, we need to expand (aq;q)_∞ and (q/a;q)_∞.
-/

/-! VERIFIED BY THE MASTER 2026-09-24: lake env lean 编过，0 error 0 sorry。原样粘贴证明体，不要改写。-/

/-- Jacobi even factor equals q-Pochhammer (q;q)_∞. -/
private lemma jtp_even_eq (a s q : ℂ) (hs0 : s ≠ 0) (hs : s ^ 2 = q) :
    ∏' n : ℕ, RNotesQseries.PartI.Ch02.jacobiProductEvenFactor s n = qPochhammerInf q q := by
  unfold qPochhammerInf
  refine tprod_congr fun n => ?_
  simp only [RNotesQseries.PartI.Ch02.jacobiProductEvenFactor]
  rw [pow_mul, hs, pow_succ]; ring

/-- Jacobi odd factor with -a*s equals q-Pochhammer (aq;q)_∞. -/
private lemma jtp_odd_eq (a s q : ℂ) (hs0 : s ≠ 0) (hs : s ^ 2 = q) :
    ∏' n : ℕ, RNotesQseries.PartI.Ch02.jacobiProductOddFactor s (-a * s) n =
      qPochhammerInf (a * q) q := by
  unfold qPochhammerInf
  refine tprod_congr fun n => ?_
  simp only [RNotesQseries.PartI.Ch02.jacobiProductOddFactor]
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; subst hs; ring

/-- Jacobi odd factor with (-a*s)⁻¹ equals q-Pochhammer (a⁻¹;q)_∞. -/
private lemma jtp_oddinv_eq (a s q : ℂ) (ha : a ≠ 0) (hs0 : s ≠ 0) (hs : s ^ 2 = q) :
    ∏' n : ℕ, RNotesQseries.PartI.Ch02.jacobiProductOddFactor s (-a * s)⁻¹ n =
      qPochhammerInf a⁻¹ q := by
  unfold qPochhammerInf
  refine tprod_congr fun n => ?_
  simp only [RNotesQseries.PartI.Ch02.jacobiProductOddFactor]
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; subst hs
  field_simp
  ring

/-- Jacobi triple product in the form needed here:
(q;q)_∞ (aq;q)_∞ (1/a;q)_∞ = Σ_{n∈ℤ} (-1)^n a^n q^(n(n+1)/2).

MASTER 2026-09-24: restated. The earlier left side `(q;q)_∞ / (aq;q)_∞` was
FALSE (at a = 0.7, q = 0.3: 0.8504654 vs -0.0890611); the right side is the
triple product, which agrees with the present left side to 1e-28 at
a = 0.7, q = 0.3 and a = 0.4+0.2i, q = -0.5. -/
lemma qPoch_ratio_expansion
    (a q : ℂ)
    (ha : a ≠ 0)
    (hq : ‖q‖ < 1) :
    qPochhammerInf q q * qPochhammerInf (a*q) q * qPochhammerInf a⁻¹ q =
      ∑' n : ℤ, (-1 : ℂ)^n * a^n * q^(n*(n+1)/2) := by
  -- Use Jacobi triple product with s such that s^2 = q and z = -a*s
  -- Then jacobiInfiniteProduct s (-a*s) = (q;q)_∞ * (aq;q)_∞ * (a⁻¹;q)_∞
  -- And jacobiInfiniteSeries s (-a*s) = Σ (-a)^n * q^(n*(n+1)/2)

  -- Case 1: q = 0
  by_cases hq0 : q = 0
  · -- When q = 0:
    -- LHS: (0;0)_∞ * (0;0)_∞ * (a⁻¹;0)_∞ = 1 * 1 * (1 - a⁻¹) = 1 - a⁻¹
    -- RHS: Σ (-1)^n * a^n * 0^(n*(n+1)/2)
    --   Only n=0 and n=-1 have 0^0 = 1, others have 0^(positive) = 0
    --   n=0: (-1)^0 * a^0 * 0^0 = 1
    --   n=-1: (-1)^(-1) * a^(-1) * 0^0 = -a⁻¹
    --   Sum = 1 - a⁻¹

    -- LHS computation
    have h1 : qPochhammerInf q q = 1 := by
      rw [hq0]
      simp [qPochhammerInf]
    have h2 : qPochhammerInf (a*q) q = 1 := by
      rw [hq0]
      simp [qPochhammerInf]
    have h3 : qPochhammerInf a⁻¹ q = 1 - a⁻¹ := by
      rw [hq0]
      simp [qPochhammerInf]
      rw [tprod_eq_prod (s := {0}) (by intro n hn; simp at hn; simp [zero_pow hn])]
      simp
    rw [h1, h2, h3]

    -- RHS computation: need to show Σ' n : ℤ, (-1)^n * a^n * 0^(n*(n+1)/2) = 1 - a⁻¹
    have h4 : ∑' n : ℤ, (-1 : ℂ)^n * a^n * q^(n*(n+1)/2) = 1 - a⁻¹ := by
      rw [hq0]
      have hz : ∀ n : ℤ, n ∉ ({0, -1} : Finset ℤ) → (n * (n + 1) / 2) ≠ 0 := by
        intro n hn h
        simp at hn
        obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
        rw [hk, show k + k = 2 * k by ring, Int.mul_ediv_cancel_left _ (by norm_num)] at h
        have : n * (n + 1) = 0 := by rw [hk, h]; rfl
        rcases mul_eq_zero.mp this with h | h <;> omega
      rw [tsum_eq_sum (s := {0, -1}) (by intro n hn; rw [zero_zpow _ (hz n hn), mul_zero])]
      simp
      ring
    rw [h4]
    ring

  -- Case 2: q ≠ 0
  · -- q ≠ 0, obtain s such that s^2 = q
    have hq_ne_zero : q ≠ 0 := hq0
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2)
    -- s^2 = q
    have hs_sq : s ^ 2 = q := by
      exact hs
    -- s ≠ 0
    have hs_ne_zero : s ≠ 0 := by
      intro h
      rw [h] at hs_sq
      simp [pow_two] at hs_sq
      exact hq_ne_zero (Eq.symm hs_sq)
    -- ‖s‖^2 = ‖q‖ < 1, so ‖s‖ < 1
    have hs_norm : ‖s‖ < 1 := by
      have h1 : ‖s‖ ^ 2 = ‖s ^ 2‖ := by
        simp [norm_pow]
      rw [hs_sq] at h1
      have h2 : 0 ≤ ‖s‖ := norm_nonneg _
      nlinarith
    -- -a*s ≠ 0
    have hz_ne_zero : -a * s ≠ 0 := by
      intro h
      have h1 : a * s = 0 := by
        simp [neg_mul, neg_eq_zero] at h ⊢
        exact h
      have h2 : a = 0 ∨ s = 0 := eq_zero_or_eq_zero_of_mul_eq_zero h1
      cases h2 with
      | inl h2 => exact ha h2
      | inr h2 => exact hs_ne_zero h2

    -- Apply Jacobi triple product
    have hJTP := RNotesQseries.PartI.Ch02.jacobiTripleProduct
      s (-a * s) hs_norm hz_ne_zero

    -- Product side: jacobiInfiniteProduct s (-a*s) = (q;q)_∞ * (aq;q)_∞ * (a⁻¹;q)_∞
    have hprod : RNotesQseries.PartI.Ch02.jacobiInfiniteProduct s (-a * s) =
        qPochhammerInf q q * qPochhammerInf (a*q) q * qPochhammerInf a⁻¹ q := by
      rw [RNotesQseries.PartI.Ch02.jacobiInfiniteProduct_eq_tprod_components s (-a * s) hs_norm]
      rw [jtp_even_eq a s q hs_ne_zero hs_sq]
      rw [jtp_odd_eq a s q hs_ne_zero hs_sq]
      rw [jtp_oddinv_eq a s q ha hs_ne_zero hs_sq]

    -- Series side: jacobiInfiniteSeries s (-a*s) = Σ (-1)^n * a^n * q^(n*(n+1)/2)
    have hseries : RNotesQseries.PartI.Ch02.jacobiInfiniteSeries s (-a * s) =
        ∑' n : ℤ, (-1 : ℂ)^n * a^n * q^(n*(n+1)/2) := by
      rw [RNotesQseries.PartI.Ch02.jacobiInfiniteSeries]
      apply tsum_congr
      intro n
      have he : n ^ 2 + n = 2 * (n * (n + 1) / 2) := by
        obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
        rw [hk, show k + k = 2 * k by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
        nlinarith [hk]
      rw [← hs_sq, show -a * s = (-1) * a * s by ring, mul_zpow, mul_zpow, mul_assoc _ (s ^ n),
        ← zpow_add₀ hs_ne_zero, add_comm n, he, zpow_mul]
      norm_cast

    -- Combine the results
    rw [← hprod, hJTP, ← hseries]

/-! The theorem `entry_4_2_1` itself lives in `Entry_4_2_1_Proof.lean` (same namespace,
identical statement): its proof uses Entry 4.2.2, which imports this file.  Moved by the
master 2026-09-25. -/

end RNotes.PartIII.Chapter04.Entry_4_2_1


