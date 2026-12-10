-- Prove2me | Definitions.hex_ce.hex_5f.Def_RNotes_P2M_PartI_entry_9_3_7_aux
-- name    : RNotes_P2M_PartI_entry_9_3_7_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T00:51:21.315246+00:00
-- url     : https://prove2.me/theorems/ce5fa96c-bcab-5324-add8-c963eec49621
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_9_3_7_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_9_3_7_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_9_3_7_aux of the rnote repository at 2f844f7d.

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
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
Auxiliary lemmas for `entry_9_3_7`: the `h = 2` Heine transformation at
`(a,b,c,q,t) = (q,-q,0,q,q^2)`, plus the finite product identity
`(q;q^2)_n (-q;q)_{2n} = (q^{2n+2};q^2)_n`.
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
open RNotes

/-- The `n`-th summand of the left series of Entry 9.3.7. -/
noncomputable def e937L (q : ℂ) (n : ℕ) : ℂ :=
  ((-1:ℂ)^n * qPoch (-q) q n * q^n) / qPoch q (q^2) (n+1)

/-- The `n`-th summand of the right series of Entry 9.3.7. -/
noncomputable def e937R (q : ℂ) (n : ℕ) : ℂ :=
  (-1:ℂ)^n * q^((3*n)*(n+1))

/-- The `n`-th summand of the left series of Entry 9.3.5 at `(Q,a) = (q^2,-1)`. -/
noncomputable def e937L2 (q : ℂ) (n : ℕ) : ℂ :=
  (qPoch (q^(2*n+2)) (q^2) n * q^(2*n)) / qPoch (q^2) (q^2) n

/-- `2 * (3n(n+1)/2) = 3n(n+1)`. -/
lemma e937_exp (n : ℕ) : 2 * (3*n*(n+1)/2) = 3*n*(n+1) := by
  rw [show 3*n*(n+1) = 3*(n*(n+1)) by ring]
  exact Nat.two_mul_div_two_of_even (Even.mul_left (Nat.even_mul_succ_self n) 3)

/-- `(q^2)^(3n(n+1)/2) = q^(3n(n+1))`. -/
lemma e937_exp2 (q : ℂ) (n : ℕ) : (q^2)^(3*n*(n+1)/2) = q^(3*n*(n+1)) := by
  rw [show (q^2)^(3*n*(n+1)/2) = q^(2*(3*n*(n+1)/2)) by rw [pow_mul]]
  rw [e937_exp]

/-- Finite product identity: `(q;q^2)_n (-q;q)_{2n} = (q^{2n+2};q^2)_n`. -/
lemma e937_finite (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    RNotes.Upstream.finiteQPoch q (q^2) n * RNotes.Upstream.finiteQPoch (-q) q (2*n) =
      RNotes.Upstream.finiteQPoch (q^(2*n+2)) (q^2) n := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hden : RNotes.Upstream.finiteQPoch (q^2) (q^2) n ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (q^2) (q^2) hq2 hq2 n
  have h1 := RNotes.finiteQPoch_mul_neg q q (2*n)
  have h2 := RNotes.finiteQPoch_even_odd q q n
  have h3 := RNotes.finiteQPoch_add (q^2) (q^2) n n
  rw [show q*q = q^2 by ring] at h2
  have harg : (q^2) * (q^2)^n = q^(2*n+2) := by
    rw [← pow_succ', ← pow_mul]
    rw [show 2*(n+1) = 2*n+2 by ring]
  rw [harg] at h3
  apply mul_left_cancel₀ hden
  calc
    RNotes.Upstream.finiteQPoch (q^2) (q^2) n *
        (RNotes.Upstream.finiteQPoch q (q^2) n *
          RNotes.Upstream.finiteQPoch (-q) q (2*n))
        = (RNotes.Upstream.finiteQPoch q (q^2) n *
            RNotes.Upstream.finiteQPoch (q^2) (q^2) n) *
          RNotes.Upstream.finiteQPoch (-q) q (2*n) := by ring
    _ = RNotes.Upstream.finiteQPoch q q (2*n) *
          RNotes.Upstream.finiteQPoch (-q) q (2*n) := by rw [← h2]
    _ = RNotes.Upstream.finiteQPoch (q^2) (q^2) (2*n) := h1
    _ = RNotes.Upstream.finiteQPoch (q^2) (q^2) (n+n) := by
          rw [show 2*n = n+n by ring]
    _ = RNotes.Upstream.finiteQPoch (q^2) (q^2) n *
          RNotes.Upstream.finiteQPoch (q^(2*n+2)) (q^2) n := h3

/-- The left summand of the `h = 2` Heine transformation at `(q,-q,0,q,q^2)`
is the `n`-th summand of Entry 9.3.5 at `(q^2, -1)`. -/
lemma e937_leftTerm (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    RNotes.PartII.Chapter01.Heine.leftTerm q (-q) 0 q (q^2) n = e937L2 q n := by
  unfold RNotes.PartII.Chapter01.Heine.leftTerm e937L2
  rw [e935_poch_eq, e935_poch_eq]
  rw [RNotes.PartII.Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter]
  rw [e937_finite q hq n]
  rw [show (q^2)^n = q^(2*n) by rw [pow_mul]]
  ring

/-- The right summand of the `h = 2` Heine transformation at `(q,-q,0,q,q^2)`
is `(1-q)` times the `n`-th summand of Entry 9.3.7. -/
lemma e937_rightTerm (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    RNotes.PartII.Chapter01.Heine.rightTerm q (-q) 0 q (q^2) n = (1-q) * e937L q n := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h1q : (1-q) ≠ 0 := by
    intro h
    have he : q = 1 := by linear_combination -h
    rw [he] at hq
    norm_num at hq
  have hden1 : RNotes.Upstream.finiteQPoch q q n ≠ 0 :=
    RNotes.finiteEulerPochhammer_ne_zero q hq n
  have hden3 : RNotes.Upstream.finiteQPoch (q^3) (q^2) n ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (q^3) (q^2) (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)) hq2 n
  unfold RNotes.PartII.Chapter01.Heine.rightTerm e937L
  rw [e935_poch_eq, e935_poch_eq]
  rw [show (0:ℂ)/(-q) = 0 by ring]
  rw [RNotes.PartII.Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter]
  rw [show q * q^2 = q^3 by ring]
  rw [← RNotes.finiteQPoch_mul_neg q q n]
  rw [show RNotes.Upstream.finiteQPoch q (q^2) (n+1) =
      (1-q) * RNotes.Upstream.finiteQPoch (q^3) (q^2) n by
        rw [RNotes.finiteQPoch_succ_head]
        ring]
  rw [neg_pow]
  field_simp [h1q, hden1, hden3]

/-- `(1-q) · (q³;q²)_∞ = (q;q²)_∞`. -/
lemma e937_shift (q : ℂ) (hq : ‖q‖ < 1) :
    (1-q) * RNotes.qPochhammerInfinity (q^3) (q^2) = RNotes.qPochhammerInfinity q (q^2) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := RNotes.qPochhammerInfinity_eq_finite_mul_shift q (q^2) hq2 1
  rw [show q * (q^2)^1 = q^3 by ring] at h
  rw [show RNotes.Upstream.finiteQPoch q (q^2) 1 = 1-q by
        simp [RNotes.Upstream.finiteQPoch]] at h
  exact h.symm

end RamanujanLostNotebook.PartI


