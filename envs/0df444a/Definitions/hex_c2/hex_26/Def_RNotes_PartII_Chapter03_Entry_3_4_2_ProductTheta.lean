-- Prove2me | Definitions.hex_c2.hex_26.Def_RNotes_PartII_Chapter03_Entry_3_4_2_ProductTheta
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_ProductTheta
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:32:15.056694+00:00
-- url     : https://prove2.me/theorems/c226fd3f-d2a8-5ed5-8db0-c5219a64b223
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_ProductTheta
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_ProductTheta` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_ProductTheta of the rnote repository at 10f18208.

import Definitions.hex_2d.hex_70.Def_RNotes_PartII_Chapter03_Entry_3_4_2

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: product-side theta series

The limiting very-well-poised side of Bailey's transformation contains the
single Ramanujan theta function `f(q⁶/a³, a³)`.  This file fixes its bilateral
term and records the exact nonnegative and strict-negative coordinates needed
by the later Cauchy normalization.  In particular, this is not the paired
theta family used for Entry 3.4.1.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes

/-- The bilateral theta coefficient on the product side of Entry 3.4.2. -/
noncomputable def baileyThetaTerm342 (a q : ℂ) (n : ℤ) : ℂ :=
  ramanujanThetaTerm (q ^ 6 / a ^ 3) (a ^ 3) n

/-- The product-side bilateral theta series before it is folded back into
Ramanujan's `f` notation. -/
noncomputable def baileyThetaSeries342 (a q : ℂ) : ℂ :=
  ∑' n : ℤ, baileyThetaTerm342 a q n

/-- At a nonnegative bilateral index, the product-side theta coefficient has
the cubic reciprocal `a` weight and exponent `3n(n+1)`. -/
theorem baileyThetaTerm342_natCast
    (a q : ℂ) (ha : a ≠ 0) (n : ℕ) :
    baileyThetaTerm342 a q (n : ℤ) =
      a⁻¹ ^ (3 * n) * q ^ (3 * n * (n + 1)) := by
  rw [baileyThetaTerm342, ramanujanThetaTerm_natCast]
  unfold thetaNatTerm
  field_simp [ha]
  have hexp : n * 6 + Nat.choose n 2 * 6 = n * 3 + n ^ 2 * 3 := by
    by_cases hn : n = 0
    · simp [hn]
    · have hchoose : 2 * Nat.choose n 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one n)
      calc
        n * 6 + Nat.choose n 2 * 6 =
            3 * (2 * n + 2 * Nat.choose n 2) := by ring
        _ = 3 * (2 * n + n * (n - 1)) := by rw [hchoose]
        _ = 3 * (n * ((n - 1) + 2)) := by ring
        _ = 3 * (n * (n + 1)) := by
          congr 2
          omega
        _ = n * 3 + n ^ 2 * 3 := by ring
  have hq : q ^ (n * 6) * q ^ (Nat.choose n 2 * 6) =
      q ^ (n * 3) * q ^ (n ^ 2 * 3) := by
    rw [← pow_add, ← pow_add, hexp]
  ring_nf
  rw [hq]

/-- At the strict-negative index `-(r+1)`, the same bilateral theta becomes
the complementary positive cubic `a` weight. -/
theorem baileyThetaTerm342_negSucc
    (a q : ℂ) (ha : a ≠ 0) (r : ℕ) :
    baileyThetaTerm342 a q (Int.negSucc r) =
      a ^ (3 * (r + 1)) * q ^ (3 * r * (r + 1)) := by
  have hindex : (Int.negSucc r : ℤ) = -((r + 1 : ℕ) : ℤ) := by
    omega
  rw [baileyThetaTerm342, hindex, ramanujanThetaTerm_neg_natCast]
  unfold thetaNatTerm
  field_simp [ha]
  have hexp : Nat.choose (1 + r) 2 * 6 = r * 3 + r ^ 2 * 3 := by
    have hchoose : 2 * Nat.choose (1 + r) 2 = (1 + r) * r := by
      rw [Nat.choose_two_right]
      simpa using Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one (1 + r))
    calc
      Nat.choose (1 + r) 2 * 6 =
          3 * (2 * Nat.choose (1 + r) 2) := by ring
      _ = 3 * ((1 + r) * r) := by rw [hchoose]
      _ = r * 3 + r ^ 2 * 3 := by ring
  ring_nf
  rw [hexp]
  have hq : q ^ (r * 3 + r ^ 2 * 3) =
      q ^ (r * 3) * q ^ (r ^ 2 * 3) := pow_add q _ _
  rw [hq]
  ring

/-- The product-side theta family is absolutely summable on the corrected
source domain because its two parameters multiply to `q⁶`. -/
theorem baileyThetaTerm342_summable
    {a q : ℂ} (h : sourceDomain a q) :
    Summable (baileyThetaTerm342 a q) := by
  unfold baileyThetaTerm342
  apply thetaSummable_of_norm_mul_lt_one
  have hprod : (q ^ 6 / a ^ 3) * a ^ 3 = q ^ 6 := by
    field_simp [h.2]
  rw [hprod, norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) h.1 (by norm_num)

/-- Folding the bilateral series into Ramanujan's notation is definitional. -/
theorem baileyThetaSeries342_eq_theta (a q : ℂ) :
    baileyThetaSeries342 a q =
      ramanujanTheta (q ^ 6 / a ^ 3) (a ^ 3) := by
  rfl

/-! ## Theta orientation produced by central Watson normalization -/

/-- The theta coefficient obtained by dividing the endpoint `8phi7`
coefficient by its central coefficient.  Its parameters are the reciprocal
orientation of the theta printed in Entry 3.4.2; the exact central prefactor
must transport this series to the printed product. -/
noncomputable def centeredBaileyThetaTerm342 (a q : ℂ) (n : ℤ) : ℂ :=
  ramanujanThetaTerm (a ^ 3 * q ^ 6) (a⁻¹ ^ 3) n

/-- The raw central theta family is the printed theta family after replacing
`a` by `a⁻¹`. -/
theorem centeredBaileyThetaTerm342_eq_inverted
    (a q : ℂ) (ha : a ≠ 0) (n : ℤ) :
    centeredBaileyThetaTerm342 a q n =
      baileyThetaTerm342 a⁻¹ q n := by
  unfold centeredBaileyThetaTerm342 baileyThetaTerm342
  have hparam : q ^ 6 / (a⁻¹) ^ 3 = a ^ 3 * q ^ 6 := by
    field_simp [ha]
  rw [hparam]

/-- The nonnegative coordinate of the centrally normalized endpoint theta. -/
theorem centeredBaileyThetaTerm342_natCast
    (a q : ℂ) (ha : a ≠ 0) (n : ℕ) :
    centeredBaileyThetaTerm342 a q (n : ℤ) =
      a ^ (3 * n) * q ^ (3 * n * (n + 1)) := by
  rw [centeredBaileyThetaTerm342_eq_inverted a q ha,
    baileyThetaTerm342_natCast a⁻¹ q (inv_ne_zero ha)]
  simp only [inv_inv]

/-- The strict-negative coordinate of the centrally normalized endpoint
theta. -/
theorem centeredBaileyThetaTerm342_negSucc
    (a q : ℂ) (ha : a ≠ 0) (r : ℕ) :
    centeredBaileyThetaTerm342 a q (Int.negSucc r) =
      a⁻¹ ^ (3 * (r + 1)) * q ^ (3 * r * (r + 1)) := by
  rw [centeredBaileyThetaTerm342_eq_inverted a q ha,
    baileyThetaTerm342_negSucc a⁻¹ q (inv_ne_zero ha)]

/-- The centrally normalized endpoint theta family is absolutely summable. -/
theorem centeredBaileyThetaTerm342_summable
    {a q : ℂ} (h : sourceDomain a q) :
    Summable (centeredBaileyThetaTerm342 a q) := by
  have hinv : sourceDomain a⁻¹ q := ⟨h.1, inv_ne_zero h.2⟩
  exact (baileyThetaTerm342_summable hinv).congr
    (fun n => (centeredBaileyThetaTerm342_eq_inverted a q h.2 n).symm)

/-- The centered theta series before product transport. -/
noncomputable def centeredBaileyThetaSeries342 (a q : ℂ) : ℂ :=
  ∑' n : ℤ, centeredBaileyThetaTerm342 a q n

/-- Folding the centrally normalized bilateral series into Ramanujan's
notation. -/
theorem centeredBaileyThetaSeries342_eq_theta
    (a q : ℂ) :
    centeredBaileyThetaSeries342 a q =
      ramanujanTheta (a ^ 3 * q ^ 6) (a⁻¹ ^ 3) := by
  rfl

end RNotes.PartII.Chapter03.Entry_3_4_2


