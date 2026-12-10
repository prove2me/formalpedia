-- Prove2me | Definitions.hex_42.hex_1b.Def_RNotes_P2M_PartI_entry_9_4_9_aux
-- name    : RNotes_P2M_PartI_entry_9_4_9_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T02:01:33.221574+00:00
-- url     : https://prove2.me/theorems/421bf631-db2a-5b9c-afb7-4b206f121e7a
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_9_4_9_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_9_4_9_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 19 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_9_4_9_aux of the rnote repository at 407891c3.

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_68.hex_66.Def_RNotes_P2M_PartI_entry_9_3_5_aux
import Definitions.hex_ff.hex_17.Def_RNotes_P2M_PartI_entry_9_3_5
import Definitions.hex_6b.hex_a2.Def_RNotes_PartII_Chapter01_Heine
import Definitions.hex_83.hex_28.Def_RNotes_PartII_Chapter01_Entry_1_7_14
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Auxiliary lemmas for `entry_9_4_9`: the `h = 2` Heine transformation at
`(a,b,c,q,t) = (0,q,-q,q,q)`, the finite product identity
`(-1;q)_{n+1} (q;q²)_{n+1} = 2 (q^{n+1};q)_{n+1}`, and the termwise
identities `A_{n+1} = B_n` and `D_{n+1} = 2 B_n`.
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
open RNotes

/-- The `n`-th summand of the left series of Entry 9.4.9. -/
noncomputable def e949L (q : ℂ) (n : ℕ) : ℂ :=
  (qPoch q (q^2) n * q^n) / qPoch (-q) q (2*n)

/-- The `n`-th summand of the right series of the Heine transformation at
`(0,q,-q,q,q)`. -/
noncomputable def e949D (q : ℂ) (n : ℕ) : ℂ :=
  (qPoch (-1) q n * qPoch q (q^2) n * q^n) / qPoch q q n

/-- The `n`-th summand of the left series of Entry 9.3.5 at `a = -q⁻¹`. -/
noncomputable def e949A (q : ℂ) (n : ℕ) : ℂ :=
  qPoch (q^n) q n * q^n / qPoch q q n

/-- The `n`-th summand of the left series of Entry 9.3.5 at `a = -q`, times `q`. -/
noncomputable def e949B (q : ℂ) (n : ℕ) : ℂ :=
  q * qPoch (q^(n+2)) q n * q^n / qPoch q q n

/-- The `n`-th summand of the right series of Entry 9.4.9. -/
noncomputable def e949R (q : ℂ) (n : ℕ) : ℂ :=
  ((-1:ℂ)^n * q^(n*(3*n+1)/2)) * (1 + q^(2*n+1))

/-- `(q²;q²)_n (q;q²)_{n+1} = (q;q)_{2n+1}`. -/
lemma e949_prod_identity (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (q^2) (q^2) n *
        RNotes.Upstream.finiteQPoch q (q^2) (n+1) =
      RNotes.Upstream.finiteQPoch q q (2*n+1) := by
  rw [RNotes.Upstream.finiteQPoch_succ q (q^2) n,
      RNotes.Upstream.finiteQPoch_succ q q (2*n),
      RNotes.finiteQPoch_even_odd q q n]
  rw [show q * q = q^2 by ring]
  rw [show (q^2)^n = q^(2*n) by rw [pow_mul]]
  rw [show q * q^(2*n) = q^(2*n+1) by rw [pow_succ']]
  ring

/-- `(-1;q)_{n+1} (q;q²)_{n+1} = 2 (q^{n+1};q)_{n+1}`. -/
lemma e949_finite_D (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-1) q (n+1) *
        RNotes.Upstream.finiteQPoch q (q^2) (n+1) =
      2 * RNotes.Upstream.finiteQPoch (q^(n+1)) q (n+1) := by
  have hden : RNotes.Upstream.finiteQPoch q q n ≠ 0 :=
    RNotes.finiteEulerPochhammer_ne_zero q hq n
  apply mul_left_cancel₀ hden
  calc
    RNotes.Upstream.finiteQPoch q q n *
        (RNotes.Upstream.finiteQPoch (-1) q (n+1) *
          RNotes.Upstream.finiteQPoch q (q^2) (n+1))
        = 2 * (RNotes.Upstream.finiteQPoch q q n *
              RNotes.Upstream.finiteQPoch (-q) q n) *
            RNotes.Upstream.finiteQPoch q (q^2) (n+1) := by
          rw [RNotes.finiteQPoch_succ_head]
          rw [show (1:ℂ) - (-1) = 2 by norm_num, show (-1:ℂ) * q = -q by ring]
          ring
    _ = 2 * RNotes.Upstream.finiteQPoch (q^2) (q^2) n *
          RNotes.Upstream.finiteQPoch q (q^2) (n+1) := by
          rw [RNotes.finiteQPoch_mul_neg q q n]
    _ = 2 * RNotes.Upstream.finiteQPoch q q (2*n+1) := by
          rw [show 2 * RNotes.Upstream.finiteQPoch (q^2) (q^2) n *
              RNotes.Upstream.finiteQPoch q (q^2) (n+1)
              = 2 * (RNotes.Upstream.finiteQPoch (q^2) (q^2) n *
                RNotes.Upstream.finiteQPoch q (q^2) (n+1)) by ring,
              e949_prod_identity]
    _ = RNotes.Upstream.finiteQPoch q q n *
          (2 * RNotes.Upstream.finiteQPoch (q^(n+1)) q (n+1)) := by
          rw [show 2*n+1 = n + (n+1) by ring,
              RNotes.finiteQPoch_add q q n (n+1),
              show q * q^n = q^(n+1) by rw [pow_succ']]
          ring

/-- `A_{n+1} = B_n`. -/
lemma e949_A_succ (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    e949A q (n+1) = e949B q n := by
  have h1 : (1 - q^(n+1)) ≠ 0 := by
    intro h
    have he : q^(n+1) = 1 := by linear_combination -h
    have hn1 : ‖q^(n+1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [he] at hn1
    norm_num at hn1
  have hden : RNotes.Upstream.finiteQPoch q q n ≠ 0 :=
    RNotes.finiteEulerPochhammer_ne_zero q hq n
  have hpow : q^(n+1) * q = q^(n+2) := by
    rw [show n+2 = n+1+1 by ring]
    exact (pow_succ q (n+1)).symm
  unfold e949A e949B
  simp only [e935_poch_eq]
  rw [RNotes.finiteQPoch_succ_head, hpow,
      RNotes.Upstream.finiteQPoch_succ q q n,
      show q * q^n = q^(n+1) by rw [pow_succ']]
  field_simp [h1, hden]
  rw [show q^(n+1) = q * q^n by rw [pow_succ']]
  ring

/-- `D_{n+1} = 2 B_n`. -/
lemma e949_D_succ (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    e949D q (n+1) = 2 * e949B q n := by
  have h1 : (1 - q^(n+1)) ≠ 0 := by
    intro h
    have he : q^(n+1) = 1 := by linear_combination -h
    have hn1 : ‖q^(n+1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [he] at hn1
    norm_num at hn1
  have hden : RNotes.Upstream.finiteQPoch q q n ≠ 0 :=
    RNotes.finiteEulerPochhammer_ne_zero q hq n
  have hpow : q^(n+1) * q = q^(n+2) := by
    rw [show n+2 = n+1+1 by ring]
    exact (pow_succ q (n+1)).symm
  unfold e949D e949B
  simp only [e935_poch_eq]
  rw [RNotes.Upstream.finiteQPoch_succ q q n,
      show q * q^n = q^(n+1) by rw [pow_succ'],
      e949_finite_D q hq n,
      RNotes.finiteQPoch_succ_head, hpow]
  field_simp [h1, hden]
  rw [show q^(n+1) = q * q^n by rw [pow_succ']]
  ring

/-- The left summand of the `h = 2` Heine transformation at `(0,q,-q,q,q)`
is the `n`-th summand of Entry 9.4.9. -/
lemma e949_leftTerm (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    RNotes.PartII.Chapter01.Heine.leftTerm 0 q (-q) q q n = e949L q n := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hden1 : RNotes.Upstream.finiteQPoch (q^2) (q^2) n ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (q^2) (q^2) hq2 hq2 n
  have hden2 : RNotes.Upstream.finiteQPoch (-q) q (2*n) ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq (2*n)
  unfold RNotes.PartII.Chapter01.Heine.leftTerm e949L
  simp only [e935_poch_eq]
  rw [RNotes.PartII.Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter]
  rw [RNotes.finiteQPoch_even_odd q q n, show q * q = q^2 by ring]
  field_simp [hden1, hden2]

/-- The right summand of the `h = 2` Heine transformation at `(0,q,-q,q,q)`
is the `n`-th summand of the Heine right series. -/
lemma e949_rightTerm (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    RNotes.PartII.Chapter01.Heine.rightTerm 0 q (-q) q q n = e949D q n := by
  unfold RNotes.PartII.Chapter01.Heine.rightTerm e949D
  simp only [e935_poch_eq]
  rw [show (-q)/q = -1 by field_simp [hq0]]
  rw [show (0:ℂ) * q = 0 by ring]
  rw [RNotes.PartII.Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter]
  ring

/-- The argument of the left summand of Entry 9.3.5 at `a = -q⁻¹`. -/
lemma e949_A_arg (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    (-(-(q⁻¹))) * q^(n+1) = q^n := by
  rw [neg_neg]
  rw [show q⁻¹ * q^(n+1) = q⁻¹ * (q * q^n) by rw [pow_succ']]
  field_simp [hq0]

/-- The natural-number exponent identity `3n(n+1)/2 = n(3n+1)/2 + n`. -/
lemma e949_natA (n : ℕ) : 3*n*(n+1)/2 = n*(3*n+1)/2 + n := by
  have h1 : 2 * (n * (3*n+1)/2) = n * (3*n+1) :=
    Nat.two_mul_div_two_of_even (by
      have h : n * (3*n+1) = n*(n+1) + 2*n^2 := by ring
      rw [h]
      exact Even.add (Nat.even_mul_succ_self n) (even_two_mul (n^2)))
  have h2 : 2 * (3*n*(n+1)/2) = 3*n*(n+1) := by
    rw [show 3*n*(n+1) = 3*(n*(n+1)) by ring]
    exact Nat.two_mul_div_two_of_even (Even.mul_left (Nat.even_mul_succ_self n) 3)
  apply Nat.mul_left_cancel (by norm_num : 0 < 2)
  calc
    2 * (3*n*(n+1)/2) = 3*n*(n+1) := h2
    _ = n*(3*n+1) + 2*n := by ring
    _ = 2*(n*(3*n+1)/2) + 2*n := by rw [h1]
    _ = 2*(n*(3*n+1)/2 + n) := (Nat.mul_add 2 (n*(3*n+1)/2) n).symm

/-- The right summand of Entry 9.3.5 at `a = -q⁻¹`, rewritten. -/
lemma e949_A_rhs (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    (-q⁻¹)^n * q^(3*n*(n+1)/2) = (-1:ℂ)^n * q^(n*(3*n+1)/2) := by
  have hqn : q^n ≠ 0 := pow_ne_zero n hq0
  rw [e949_natA, pow_add, neg_pow, inv_pow]
  field_simp [hqn]

/-- The argument of the left summand of Entry 9.3.5 at `a = -q`. -/
lemma e949_B_arg (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    (-(-q)) * q^(n+1) = q^(n+2) := by
  rw [neg_neg]
  exact (pow_succ' q (n+1)).symm

/-- The right summand of Entry 9.3.5 at `a = -q`, rewritten. -/
lemma e949_B_rhs (q : ℂ) (n : ℕ) :
    (-q)^n * q^(3*n*(n+1)/2) =
      (-1:ℂ)^n * q^(n*(3*n+1)/2 + 2*n) := by
  have hnat : n + 3*n*(n+1)/2 = n*(3*n+1)/2 + 2*n := by
    rw [Nat.add_comm n (3*n*(n+1)/2), e949_natA]
    ring
  rw [neg_pow]
  rw [show (-1:ℂ)^n * q^n * q^(3*n*(n+1)/2) =
      (-1:ℂ)^n * (q^n * q^(3*n*(n+1)/2)) by ring]
  rw [show q^n * q^(3*n*(n+1)/2) = q^(n + 3*n*(n+1)/2) by rw [pow_add]]
  rw [hnat]

/-- Splitting the right summand of Entry 9.4.9. -/
lemma e949_R_split (q : ℂ) (n : ℕ) :
    e949R q n = (-1:ℂ)^n * q^(n*(3*n+1)/2) +
      q * ((-1:ℂ)^n * q^(n*(3*n+1)/2 + 2*n)) := by
  have h1 : q^(n*(3*n+1)/2) * q^(2*n+1) = q^(n*(3*n+1)/2 + 2*n+1) := by
    rw [← pow_add]
    congr 1
  have h2 : q * q^(n*(3*n+1)/2 + 2*n) = q^(n*(3*n+1)/2 + 2*n+1) := by
    rw [show n*(3*n+1)/2 + 2*n+1 = (n*(3*n+1)/2 + 2*n) + 1 by ring, pow_succ]
    ring
  unfold e949R
  rw [mul_add, mul_one]
  rw [show (-1:ℂ)^n * q^(n*(3*n+1)/2) * q^(2*n+1) =
      (-1:ℂ)^n * (q^(n*(3*n+1)/2) * q^(2*n+1)) by ring]
  rw [h1]
  rw [show q * ((-1:ℂ)^n * q^(n*(3*n+1)/2 + 2*n)) =
      (-1:ℂ)^n * (q * q^(n*(3*n+1)/2 + 2*n)) by ring]
  rw [h2]

/-- `D_0 = 1`. -/
lemma e949_D_zero (q : ℂ) : e949D q 0 = 1 := by
  simp [e949D, qPoch]

/-- `A_0 = 1`. -/
lemma e949_A_zero (q : ℂ) : e949A q 0 = 1 := by
  simp [e949A, qPoch]

end RamanujanLostNotebook.PartI


