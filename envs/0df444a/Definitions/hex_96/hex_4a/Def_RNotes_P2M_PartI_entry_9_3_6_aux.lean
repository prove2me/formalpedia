-- Prove2me | Definitions.hex_96.hex_4a.Def_RNotes_P2M_PartI_entry_9_3_6_aux
-- name    : RNotes_P2M_PartI_entry_9_3_6_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T00:51:09.668243+00:00
-- url     : https://prove2.me/theorems/964a56dc-3a5b-57a1-8bb0-babbdfce755f
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_9_3_6_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_9_3_6_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_9_3_6_aux of the rnote repository at 2f844f7d.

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
Auxiliary lemmas for `entry_9_3_6`: the `h = 2` Heine transformation at
`(a,b,c,q,t) = (0,q,-q^2,q,q)`, plus the finite product identity
`(-q;q)_m (q;q^2)_m = (q^{m+1};q)_m`.
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
open RNotes

/-- The `n`-th summand of the left series of Entry 9.3.6. -/
noncomputable def e936L (q : ℂ) (n : ℕ) : ℂ :=
  (qPoch q (q^2) n * q^n) / qPoch (-q) q (2*n+1)

/-- The `n`-th summand of the left series of Entry 9.3.5 at `a = -1`. -/
noncomputable def e936L5 (q : ℂ) (n : ℕ) : ℂ :=
  (qPoch (q^(n+1)) q n * q^n) / qPoch q q n

/-- The `n`-th summand of the right series of Entry 9.3.6. -/
noncomputable def e936R (q : ℂ) (n : ℕ) : ℂ :=
  (-1:ℂ)^n * q^((3*n*(n+1))/2)

/-- Finite product identity: `(-q;q)_m (q;q^2)_m = (q^{m+1};q)_m`. -/
lemma e936_finite (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    RNotes.Upstream.finiteQPoch (-q) q m * RNotes.Upstream.finiteQPoch q (q^2) m =
      RNotes.Upstream.finiteQPoch (q^(m+1)) q m := by
  have hden : RNotes.Upstream.finiteQPoch q q m ≠ 0 :=
    RNotes.finiteEulerPochhammer_ne_zero q hq m
  have h1 := RNotes.finiteQPoch_mul_neg q q m
  have h2 := RNotes.finiteQPoch_even_odd q q m
  have h3 := RNotes.finiteQPoch_add q q m m
  rw [show q*q = q^2 by ring] at h2
  rw [show q * q^m = q^(m+1) by rw [pow_succ']] at h3
  apply mul_left_cancel₀ hden
  calc
    RNotes.Upstream.finiteQPoch q q m *
        (RNotes.Upstream.finiteQPoch (-q) q m *
          RNotes.Upstream.finiteQPoch q (q^2) m)
        = (RNotes.Upstream.finiteQPoch q q m * RNotes.Upstream.finiteQPoch (-q) q m) *
          RNotes.Upstream.finiteQPoch q (q^2) m := by ring
    _ = RNotes.Upstream.finiteQPoch (q^2) (q^2) m *
          RNotes.Upstream.finiteQPoch q (q^2) m := by rw [h1]
    _ = RNotes.Upstream.finiteQPoch q (q^2) m *
          RNotes.Upstream.finiteQPoch (q^2) (q^2) m := by ring
    _ = RNotes.Upstream.finiteQPoch q q (2*m) := h2.symm
    _ = RNotes.Upstream.finiteQPoch q q (m+m) := by rw [show 2*m = m+m by ring]
    _ = RNotes.Upstream.finiteQPoch q q m *
          RNotes.Upstream.finiteQPoch (q^(m+1)) q m := h3

/-- The left summand of the `h = 2` Heine transformation at `(0,q,-q²,q,q)`
is `(1+q)` times the `n`-th summand of Entry 9.3.6. -/
lemma e936_leftTerm (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    RNotes.PartII.Chapter01.Heine.leftTerm 0 q (-(q^2)) q q n = (1+q) * e936L q n := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hden1 : RNotes.Upstream.finiteQPoch (q^2) (q^2) n ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (q^2) (q^2) hq2 hq2 n
  have hden2 : RNotes.Upstream.finiteQPoch (-(q^2)) q (2*n) ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-(q^2)) q (by simpa using hq2) hq (2*n)
  have h1q : (1+q) ≠ 0 := by
    intro h
    have he : q = -1 := by linear_combination h
    rw [he] at hq
    norm_num at hq
  unfold RNotes.PartII.Chapter01.Heine.leftTerm e936L
  rw [e935_poch_eq, e935_poch_eq]
  rw [RNotes.PartII.Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter]
  rw [one_mul]
  have h2 := RNotes.finiteQPoch_even_odd q q n
  rw [show q*q = q^2 by ring] at h2
  rw [h2]
  have hs := RNotes.finiteQPoch_succ_head (-q) q (2*n)
  rw [show -q * q = -(q^2) by ring, show (1:ℂ) - (-q) = 1+q by ring] at hs
  rw [hs]
  field_simp [hden1, hden2, h1q]

/-- The right summand of the `h = 2` Heine transformation at `(0,q,-q²,q,q)`
is the `m`-th summand of Entry 9.3.5 at `a = -1`. -/
lemma e936_rightTerm (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m : ℕ) :
    RNotes.PartII.Chapter01.Heine.rightTerm 0 q (-(q^2)) q q m = e936L5 q m := by
  unfold RNotes.PartII.Chapter01.Heine.rightTerm e936L5
  rw [e935_poch_eq, e935_poch_eq]
  rw [show (0:ℂ) * q = 0 by ring]
  rw [RNotes.PartII.Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter]
  rw [show (-(q^2))/q = -q by field_simp [hq0]]
  rw [e936_finite q hq m]
  ring

/-- `(1+q) · (−q²;q)_∞ = (−q;q)_∞`. -/
lemma e936_shift (q : ℂ) (hq : ‖q‖ < 1) :
    (1+q) * RNotes.qPochhammerInfinity (-(q^2)) q = RNotes.qPochhammerInfinity (-q) q := by
  have h := RNotes.qPochhammerInfinity_eq_finite_mul_shift (-q) q hq 1
  rw [show (-q) * q^1 = -(q^2) by ring] at h
  rw [show RNotes.Upstream.finiteQPoch (-q) q 1 = 1+q by
        simp [RNotes.Upstream.finiteQPoch]] at h
  exact h.symm

end RamanujanLostNotebook.PartI


