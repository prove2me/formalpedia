-- Prove2me | Definitions.hex_c4.hex_00.Def_RNotes_PartII_Chapter03_Entry_3_4_7_SemiFinite
-- name    : RNotes_PartII_Chapter03_Entry_3_4_7_SemiFinite
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:42:50.233049+00:00
-- url     : https://prove2.me/theorems/c400578f-2927-5987-af0a-0813cdac69a4
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_7_SemiFinite
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_7_SemiFinite` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 46 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_7_SemiFinite of the rnote repository at ff7e780a.

import Definitions.hex_ff.hex_9e.Def_RNotes_PartII_Chapter03_Entry_3_4_7
import Definitions.hex_cd.hex_1e.Def_RNotes_PartII_Chapter02_Entry_2_2_3

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Entry 3.4.7: a semi-finite confluent Sears bridge

The limiting specialization of Bailey's `2psi2` transformation needed for
Entry 3.4.7 is already contained in the denominator-free form of Entry
2.2.3.  At radius `m`, use the three parameters

```text
  alpha = q^(-2m-1)/(a*b),   beta = q^(-m)/b,   c = q^(-m)/a.
```

Then `beta*c/alpha=q`.  The right extended series in Entry 2.2.3 is the
left bilateral kernel centered at `-m`, while its left extended series is
the correspondingly centered Lambert kernel.  Keeping the shifted infinite
tails intact removes all auxiliary poles at negative powers of `q`.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_7

open RNotes
open Filter
open scoped Topology

/-! ## The exact Entry 2.2.3 specialization -/

noncomputable def semiAlpha (a b q : ℂ) (m : ℕ) : ℂ :=
  q⁻¹ ^ (2 * m + 1) / (a * b)

noncomputable def semiBeta (b q : ℂ) (m : ℕ) : ℂ :=
  q⁻¹ ^ m / b

noncomputable def semiGamma (a q : ℂ) (m : ℕ) : ℂ :=
  q⁻¹ ^ m / a

/-- The stable normalization after both shifted infinite tails are split at
radius `m`.  Its only denominators are products already present in the final
source formula. -/
noncomputable def semiNormalization (a b q : ℂ) (m : ℕ) : ℂ :=
  (a * b) ^ m * q ^ (m ^ 2) /
    (qPochhammerInfinity (-q / a) q *
      qPochhammerInfinity (-q / b) q)

noncomputable def semiLeftExtended (a b q : ℂ) (m : ℕ) : ℂ :=
  semiNormalization a b q m *
    Chapter02.Entry_2_2_3.rightExtendedSeries
      (semiAlpha a b q m) (semiBeta b q m) (semiGamma a q m) q

noncomputable def semiRightExtended (a b q : ℂ) (m : ℕ) : ℂ :=
  semiNormalization a b q m *
    Chapter02.Entry_2_2_3.leftExtendedSeries
      (semiAlpha a b q m) (semiBeta b q m) (semiGamma a q m) q

/-- The denominator-free Entry 2.2.3 identity gives the exact fixed-radius
bridge without any genericity assumptions on `a` or `b`. -/
theorem semiExtended_identity (a b q : ℂ) (m : ℕ) (hq : ‖q‖ < 1) :
    semiLeftExtended a b q m = semiRightExtended a b q m := by
  have h := Chapter02.Entry_2_2_3.correctedIdentity
    (semiAlpha a b q m) (semiBeta b q m) (semiGamma a q m) q hq
  rw [Chapter02.Entry_2_2_3.correctedStatement] at h
  unfold semiLeftExtended semiRightExtended
  rw [h]

/-! ## Parameter arithmetic -/

theorem semi_parameters_balance
    (a b q : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (m : ℕ) :
    semiBeta b q m * semiGamma a q m / semiAlpha a b q m = q := by
  unfold semiAlpha semiBeta semiGamma
  field_simp [ha, hb, hq]
  rw [show 2 * m + 1 = m + m + 1 by omega, pow_add, pow_add]
  field_simp [hq]

/-- The finite reversal which turns the remaining centered numerator into
the source prefix `(-a*q;q)_m`. -/
theorem semi_reversal (a q : ℂ) (ha : a ≠ 0) (hq : q ≠ 0) (m : ℕ) :
    a ^ m * q ^ RNotesQseries.triangular m *
        Upstream.finiteQPoch (-q⁻¹ ^ m / a) q m =
      Upstream.finiteQPoch (-a * q) q m := by
  have hx : -1 / a ≠ 0 := div_ne_zero (by norm_num) ha
  have hrev := Entry_3_4_1.finiteQPoch_reverse
    (-1 / a) q hx hq m
  have hparam : (-1 / a) * q⁻¹ ^ m = -q⁻¹ ^ m / a := by ring
  have htarget : q / (-1 / a) = -a * q := by field_simp [ha]
  rw [hparam, htarget] at hrev
  rw [hrev]
  have hscalar : a ^ m * (1 / a) ^ m = 1 := by
    rw [← mul_pow]
    field_simp [ha]
    simp
  have hqscalar :
      q ^ RNotesQseries.triangular m *
          q⁻¹ ^ (m * (m + 1) / 2) = 1 := by
    rw [RNotesQseries.triangular, ← mul_pow]
    field_simp [hq]
    simp
  rw [show -(-1 / a) = 1 / a by ring]
  calc
    a ^ m * q ^ RNotesQseries.triangular m *
          ((1 / a) ^ m * q⁻¹ ^ (m * (m + 1) / 2) *
            Upstream.finiteQPoch (-a * q) q m) =
        (a ^ m * (1 / a) ^ m) *
          (q ^ RNotesQseries.triangular m *
            q⁻¹ ^ (m * (m + 1) / 2)) *
          Upstream.finiteQPoch (-a * q) q m := by ring
    _ = Upstream.finiteQPoch (-a * q) q m := by
      rw [hscalar, hqscalar, one_mul, one_mul]

/-! ## The centered left kernel -/

noncomputable def semiLeftTerm (a b q : ℂ) (m n : ℕ) : ℂ :=
  semiNormalization a b q m *
    Chapter02.Entry_2_2_3.rightExtendedTerm
      (semiAlpha a b q m) (semiBeta b q m) (semiGamma a q m) q n

theorem neg_q_div_a_infinity_ne_zero
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) :
    qPochhammerInfinity (-q / a) q ≠ 0 := by
  exact qPochhammerInfinity_ne_zero_of_finiteQPoch
    (-q / a) q h.1 (entry_2_3_1_denominatorAdmissible hden)

private theorem semiAlpha_ne_zero
    {a b q : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (m : ℕ) :
    semiAlpha a b q m ≠ 0 := by
  unfold semiAlpha
  exact div_ne_zero (pow_ne_zero _ (inv_ne_zero hq)) (mul_ne_zero ha hb)

private theorem mul_mul_inv_cancel_two
    (A B X : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) :
    A * B * X * A⁻¹ * B⁻¹ = X := by
  calc
    A * B * X * A⁻¹ * B⁻¹ = (A * A⁻¹) * (B * B⁻¹) * X := by ring
    _ = X := by rw [mul_inv_cancel₀ hA, mul_inv_cancel₀ hB]; ring

private theorem semi_left_scalar_natAdd
    (a b q : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0)
    (m k : ℕ) :
    (a * b) ^ m * q ^ (m ^ 2) *
        semiAlpha a b q m ^ (m + k) *
        q ^ ((m + k) ^ 2 + (m + k)) =
      (1 / (a * b)) ^ k * q ^ (k ^ 2) := by
  have hX : a * b ≠ 0 := mul_ne_zero ha hb
  have hexp :
      m ^ 2 + ((m + k) ^ 2 + (m + k)) =
        (2 * m + 1) * (m + k) + k ^ 2 := by
    ring
  have hXpow :
      (a * b) ^ m / (a * b) ^ (m + k) = (1 / (a * b)) ^ k := by
    rw [pow_add]
    rw [one_div, inv_pow]
    field_simp [hX]
  have hqpow :
      q ^ (m ^ 2) * q⁻¹ ^ ((2 * m + 1) * (m + k)) *
          q ^ ((m + k) ^ 2 + (m + k)) = q ^ (k ^ 2) := by
    calc
      q ^ (m ^ 2) * q⁻¹ ^ ((2 * m + 1) * (m + k)) *
            q ^ ((m + k) ^ 2 + (m + k)) =
          q⁻¹ ^ ((2 * m + 1) * (m + k)) *
            q ^ (m ^ 2 + ((m + k) ^ 2 + (m + k))) := by
              rw [pow_add]
              ring
      _ = q⁻¹ ^ ((2 * m + 1) * (m + k)) *
            q ^ ((2 * m + 1) * (m + k) + k ^ 2) := by rw [hexp]
      _ = (q⁻¹ ^ ((2 * m + 1) * (m + k)) *
            q ^ ((2 * m + 1) * (m + k))) * q ^ (k ^ 2) := by
              rw [pow_add]
              ring
      _ = q ^ (k ^ 2) := by
              rw [inv_pow]
              field_simp [hq]
  unfold semiAlpha
  rw [div_pow, ← pow_mul]
  calc
    (a * b) ^ m * q ^ m ^ 2 *
          (q⁻¹ ^ ((2 * m + 1) * (m + k)) / (a * b) ^ (m + k)) *
          q ^ ((m + k) ^ 2 + (m + k)) =
        ((a * b) ^ m / (a * b) ^ (m + k)) *
          (q ^ (m ^ 2) * q⁻¹ ^ ((2 * m + 1) * (m + k)) *
            q ^ ((m + k) ^ 2 + (m + k))) := by ring
    _ = (1 / (a * b)) ^ k * q ^ (k ^ 2) := by rw [hXpow, hqpow]

/-- The tail beginning at the center `m` is exactly the nonnegative source
kernel, with the common factor `1+a` restored. -/
theorem semiLeftTerm_natAdd
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) (hq0 : q ≠ 0)
    (m k : ℕ) :
    semiLeftTerm a b q m (m + k) = (1 + a) * firstTerm a b q k := by
  have ha := h.2.1
  have hb := h.2.2
  have hAinf := neg_q_div_a_infinity_ne_zero h hden
  have hBinf := hden.2.2.2.2
  have hAfin := entry_2_3_1_denominatorAdmissible hden k
  have hBfin := hden.2.1 k
  have hEuler := finiteEulerPochhammer_ne_zero q h.1 (m + k)
  have hbalance := semi_parameters_balance a b q ha hb hq0 m
  have hright := Chapter02.Entry_2_2_3.rightNumerator_eq_literal
    (semiAlpha a b q m) (semiBeta b q m) (semiGamma a q m) q (m + k)
      (semiAlpha_ne_zero ha hb hq0 m)
  rw [hbalance] at hright
  have hparamA :
      -semiGamma a q m * q * q ^ (m + k) =
        (-q / a) * q ^ k := by
    unfold semiGamma
    field_simp [ha, hq0]
    rw [pow_add]
    have hc : (1 / q) ^ m * q ^ m = 1 := by
      rw [one_div, inv_pow]
      field_simp [hq0]
    rw [← mul_assoc, hc]
    ring
  have hparamB :
      -semiBeta b q m * q * q ^ (m + k) =
        (-q / b) * q ^ k := by
    unfold semiBeta
    field_simp [hb, hq0]
    rw [pow_add]
    have hc : (1 / q) ^ m * q ^ m = 1 := by
      rw [one_div, inv_pow]
      field_simp [hq0]
    rw [← mul_assoc, hc]
    ring
  have hsplitA := qPochhammerInfinity_eq_finite_mul_shift
    (-q / a) q h.1 k
  have hsplitB := qPochhammerInfinity_eq_finite_mul_shift
    (-q / b) q h.1 k
  have htailA :
      qPochhammerInfinity ((-q / a) * q ^ k) q =
        qPochhammerInfinity (-q / a) q /
          Upstream.finiteQPoch (-q / a) q k := by
    apply (eq_div_iff hAfin).2
    rw [hsplitA]
    ring
  have htailB :
      qPochhammerInfinity ((-q / b) * q ^ k) q =
        qPochhammerInfinity (-q / b) q /
          Upstream.finiteQPoch (-q / b) q k := by
    apply (eq_div_iff hBfin).2
    rw [hsplitB]
    ring
  rw [semiLeftTerm, Chapter02.Entry_2_2_3.rightExtendedTerm,
    hright, hparamA, hparamB, htailA, htailB]
  rw [semiNormalization, firstTerm,
    finiteQPoch_neg_inv_succ_shift]
  have hone := one_add_a_ne_zero ha hden
  have hshift : 1 + 1 / a = (1 + a) / a := by
    field_simp [ha]
    ring
  rw [hshift]
  have hscalar := semi_left_scalar_natAdd a b q ha hb hq0 m k
  have hAinf' : qPochhammerInfinity (-(q / a)) q ≠ 0 := by
    convert hAinf using 1 <;> (try rfl) <;> ring
  have hBinf' : qPochhammerInfinity (-(q / b)) q ≠ 0 := by
    convert hBinf using 1 <;> (try rfl) <;> ring
  have hAfin' : Upstream.finiteQPoch (-(q / a)) q k ≠ 0 := by
    convert hAfin using 1 <;> (try rfl) <;> ring
  have hBfin' : Upstream.finiteQPoch (-(q / b)) q k ≠ 0 := by
    convert hBfin using 1 <;> (try rfl) <;> ring
  field_simp [hAinf', hBinf', hAfin', hBfin', hEuler, ha, hb, hone]
  ring_nf at hscalar ⊢
  rw [hscalar]
  field_simp [ha, hb, hone]

private theorem semi_left_scalar_add_left
    (a b q : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0)
    (N s : ℕ) :
    (a * b) ^ (N + s) * q ^ ((N + s) ^ 2) *
        semiAlpha a b q (N + s) ^ N * q ^ (N ^ 2 + N) =
      (a * b) ^ s * q ^ (s ^ 2) := by
  have hX : a * b ≠ 0 := mul_ne_zero ha hb
  have hexp :
      (N + s) ^ 2 + (N ^ 2 + N) =
        (2 * (N + s) + 1) * N + s ^ 2 := by
    ring
  unfold semiAlpha
  rw [div_pow, ← pow_mul]
  have hXpow : (a * b) ^ (N + s) / (a * b) ^ N = (a * b) ^ s := by
    rw [pow_add]
    field_simp [hX]
  have hqpow :
      q ^ ((N + s) ^ 2) * q⁻¹ ^ ((2 * (N + s) + 1) * N) *
          q ^ (N ^ 2 + N) = q ^ (s ^ 2) := by
    calc
      q ^ ((N + s) ^ 2) * q⁻¹ ^ ((2 * (N + s) + 1) * N) *
            q ^ (N ^ 2 + N) =
          q⁻¹ ^ ((2 * (N + s) + 1) * N) *
            q ^ ((N + s) ^ 2 + (N ^ 2 + N)) := by
              rw [pow_add]
              ring
      _ = q⁻¹ ^ ((2 * (N + s) + 1) * N) *
            q ^ ((2 * (N + s) + 1) * N + s ^ 2) := by rw [hexp]
      _ = (q⁻¹ ^ ((2 * (N + s) + 1) * N) *
            q ^ ((2 * (N + s) + 1) * N)) * q ^ (s ^ 2) := by
              rw [pow_add]
              ring
      _ = q ^ (s ^ 2) := by
              rw [inv_pow]
              field_simp [hq]
  calc
    (a * b) ^ (N + s) * q ^ (N + s) ^ 2 *
          (q⁻¹ ^ ((2 * (N + s) + 1) * N) / (a * b) ^ N) *
          q ^ (N ^ 2 + N) =
        ((a * b) ^ (N + s) / (a * b) ^ N) *
          (q ^ ((N + s) ^ 2) * q⁻¹ ^ ((2 * (N + s) + 1) * N) *
            q ^ (N ^ 2 + N)) := by ring
    _ = (a * b) ^ s * q ^ (s ^ 2) := by rw [hXpow, hqpow]

/-- The prefix before the center is the reflected negative source kernel.
Writing the radius as `N+(r+1)` avoids subtraction in all power identities. -/
theorem semiLeftTerm_add_left
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) (hq0 : q ≠ 0)
    (N r : ℕ) :
    semiLeftTerm a b q (N + (r + 1)) N =
      (1 + a) * secondTerm a b q r := by
  have ha := h.2.1
  have hb := h.2.2
  let s : ℕ := r + 1
  have hs0 : s ≠ 0 := by simp [s]
  have hAinf := neg_q_div_a_infinity_ne_zero h hden
  have hBinf := hden.2.2.2.2
  have hEuler := finiteEulerPochhammer_ne_zero q h.1 N
  have hbalance := semi_parameters_balance a b q ha hb hq0 (N + s)
  have hright := Chapter02.Entry_2_2_3.rightNumerator_eq_literal
    (semiAlpha a b q (N + s)) (semiBeta b q (N + s))
      (semiGamma a q (N + s)) q N
      (semiAlpha_ne_zero ha hb hq0 (N + s))
  rw [hbalance] at hright
  have hcancel (t : ℕ) : q⁻¹ ^ t * q ^ t = 1 := by
    rw [inv_pow]
    field_simp [hq0]
  have hparamA :
      -semiGamma a q (N + s) * q * q ^ N =
        (-q / a) * q⁻¹ ^ s := by
    unfold semiGamma
    rw [pow_add]
    field_simp [ha, hq0]
    rw [one_div, hcancel]
  have hparamB :
      -semiBeta b q (N + s) * q * q ^ N =
        (-q / b) * q⁻¹ ^ s := by
    unfold semiBeta
    rw [pow_add]
    field_simp [hb, hq0]
    rw [one_div, hcancel]
  have hshiftA : ((-q / a) * q⁻¹ ^ s) * q ^ s = -q / a := by
    rw [mul_assoc, hcancel, mul_one]
  have hshiftB : ((-q / b) * q⁻¹ ^ s) * q ^ s = -q / b := by
    rw [mul_assoc, hcancel, mul_one]
  have hsplitA := qPochhammerInfinity_eq_finite_mul_shift
    ((-q / a) * q⁻¹ ^ s) q h.1 s
  have hsplitB := qPochhammerInfinity_eq_finite_mul_shift
    ((-q / b) * q⁻¹ ^ s) q h.1 s
  rw [hshiftA] at hsplitA
  rw [hshiftB] at hsplitB
  have hparamFin : (-q / a) * q⁻¹ ^ s = (-1 / a) * q⁻¹ ^ r := by
    simp only [s, pow_succ, inv_pow]
    field_simp [ha, hq0]
  have hAfin :
      Upstream.finiteQPoch ((-q / a) * q⁻¹ ^ s) q s =
        (1 + 1 / a) *
          Upstream.finiteQPoch ((-1 / a) * q⁻¹ ^ r) q r := by
    rw [hparamFin]
    change Upstream.finiteQPoch ((-1 / a) * q⁻¹ ^ r) q (r + 1) = _
    rw [Upstream.finiteQPoch_succ]
    have hfactor :
        1 - (-1 / a * q⁻¹ ^ r) * q ^ r = 1 + 1 / a := by
      rw [mul_assoc, hcancel, mul_one]
      ring
    rw [hfactor]
    ring
  rw [semiLeftTerm, Chapter02.Entry_2_2_3.rightExtendedTerm,
    hright, hparamA, hparamB, hsplitA, hsplitB, semiNormalization]
  have hscalar := semi_left_scalar_add_left a b q ha hb hq0 N s
  dsimp only [s] at *
  have hAinfNorm : qPochhammerInfinity (-(q * a⁻¹)) q ≠ 0 := by
    convert hAinf using 1 <;> (try rfl) <;> field_simp [ha]
  have hBinfNorm : qPochhammerInfinity (-(q * b⁻¹)) q ≠ 0 := by
    convert hBinf using 1 <;> (try rfl) <;> field_simp [hb]
  have hAinfParen' : qPochhammerInfinity (-(q / a)) q ≠ 0 := by
    convert hAinf using 1 <;> (try rfl) <;> ring
  have hBinfParen' : qPochhammerInfinity (-(q / b)) q ≠ 0 := by
    convert hBinf using 1 <;> (try rfl) <;> ring
  have hAinfParen : qPochhammerInfinity (-(q / a)) q ≠ 0 := by
    convert hAinf using 1 <;> (try rfl) <;> ring
  have hBinfParen : qPochhammerInfinity (-(q / b)) q ≠ 0 := by
    convert hBinf using 1 <;> (try rfl) <;> ring
  change
    ((a * b) ^ (N + (r + 1)) * q ^ ((N + (r + 1)) ^ 2) /
        (qPochhammerInfinity (-q / a) q *
          qPochhammerInfinity (-q / b) q)) *
      ((Upstream.finiteQPoch ((-q / b) * q⁻¹ ^ (r + 1)) q (r + 1) *
            qPochhammerInfinity (-q / b) q) *
        (Upstream.finiteQPoch ((-q / a) * q⁻¹ ^ (r + 1)) q (r + 1) *
            qPochhammerInfinity (-q / a) q) *
        (Upstream.finiteQPoch q q N *
            semiAlpha a b q (N + (r + 1)) ^ N) *
        q ^ (N ^ 2 + N) / Upstream.finiteQPoch q q N) = _
  calc
    _ = ((a * b) ^ (N + (r + 1)) * q ^ ((N + (r + 1)) ^ 2) *
          semiAlpha a b q (N + (r + 1)) ^ N * q ^ (N ^ 2 + N)) *
        Upstream.finiteQPoch ((-q / a) * q⁻¹ ^ (r + 1)) q (r + 1) *
        Upstream.finiteQPoch ((-q / b) * q⁻¹ ^ (r + 1)) q (r + 1) := by
          have hAB : qPochhammerInfinity (-q / a) q *
              qPochhammerInfinity (-q / b) q ≠ 0 :=
            mul_ne_zero hAinf hBinf
          simp only [div_eq_mul_inv]
          calc
            _ = ((qPochhammerInfinity (-q / a) q *
                    qPochhammerInfinity (-q / b) q) *
                  (qPochhammerInfinity (-q / a) q *
                    qPochhammerInfinity (-q / b) q)⁻¹) *
                (Upstream.finiteQPoch q q N *
                  (Upstream.finiteQPoch q q N)⁻¹) *
                (((a * b) ^ (N + (r + 1)) * q ^ ((N + (r + 1)) ^ 2) *
                    semiAlpha a b q (N + (r + 1)) ^ N * q ^ (N ^ 2 + N)) *
                  Upstream.finiteQPoch ((-q / a) * q⁻¹ ^ (r + 1)) q (r + 1) *
                  Upstream.finiteQPoch ((-q / b) * q⁻¹ ^ (r + 1)) q (r + 1)) := by
                    ring
            _ = _ := by
              rw [mul_inv_cancel₀ hAB, mul_inv_cancel₀ hEuler]
              ring
    _ = (a * b) ^ (r + 1) * q ^ ((r + 1) ^ 2) *
        Upstream.finiteQPoch ((-q / a) * q⁻¹ ^ (r + 1)) q (r + 1) *
        Upstream.finiteQPoch ((-q / b) * q⁻¹ ^ (r + 1)) q (r + 1) := by
          rw [hscalar]
    _ = (1 + a) * secondTerm a b q r := by
      rw [hAfin, ← negativeBilateralTerm_eq_secondTerm a b q ha hb hq0 r]
      rw [negativeBilateralTerm]
      field_simp [ha]
      ring

/-! ## Assembly and limit of the source side -/

theorem semiLeftTerm_summable
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) (hq0 : q ≠ 0) (m : ℕ) :
    Summable (semiLeftTerm a b q m) := by
  have htail : Summable
      (fun k : ℕ => semiLeftTerm a b q m (k + m)) := by
    apply ((firstTerm_summable h hden).mul_left (1 + a)).congr
    intro k
    rw [Nat.add_comm]
    exact (semiLeftTerm_natAdd h hden hq0 m k).symm
  exact (summable_nat_add_iff m).mp htail

theorem semiLeftExtended_eq
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) (hq0 : q ≠ 0) (m : ℕ) :
    semiLeftExtended a b q m =
      (1 + a) * (firstSeries a b q +
        ∑ r ∈ Finset.range m, secondTerm a b q r) := by
  have hsum := semiLeftTerm_summable h hden hq0 m
  have hprefix :
      (∑ n ∈ Finset.range m, semiLeftTerm a b q m n) =
        (1 + a) * ∑ r ∈ Finset.range m, secondTerm a b q r := by
    rw [← Finset.sum_range_reflect
      (fun n => semiLeftTerm a b q m n) m]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hrm : r < m := Finset.mem_range.mp hr
    have hadd : m - 1 - r + (r + 1) = m := by omega
    simpa [hadd] using
      semiLeftTerm_add_left h hden hq0 (m - 1 - r) r
  have htail :
      (∑' k : ℕ, semiLeftTerm a b q m (k + m)) =
        (1 + a) * firstSeries a b q := by
    rw [firstSeries, ← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [Nat.add_comm]
    exact semiLeftTerm_natAdd h hden hq0 m k
  rw [semiLeftExtended, Chapter02.Entry_2_2_3.rightExtendedSeries,
    ← tsum_mul_left]
  change (∑' n : ℕ, semiLeftTerm a b q m n) = _
  rw [← hsum.sum_add_tsum_nat_add m, hprefix, htail]
  ring

theorem tendsto_semiLeftExtended
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) (hq0 : q ≠ 0) :
    Tendsto (fun m : ℕ => semiLeftExtended a b q m) atTop
      (nhds ((1 + a) * (firstSeries a b q + secondSeries a b q))) := by
  have ht : Tendsto
      (fun m : ℕ => ∑ r ∈ Finset.range m, secondTerm a b q r)
      atTop (nhds (secondSeries a b q)) := by
    unfold secondSeries
    exact (secondTerm_summable h).hasSum.tendsto_sum_nat
  have hinner : Tendsto
      (fun m : ℕ => firstSeries a b q +
        ∑ r ∈ Finset.range m, secondTerm a b q r)
      atTop (nhds (firstSeries a b q + secondSeries a b q)) :=
    tendsto_const_nhds.add ht
  have hfull : Tendsto
      (fun m : ℕ => (1 + a) * (firstSeries a b q +
        ∑ r ∈ Finset.range m, secondTerm a b q r))
      atTop (nhds ((1 + a) *
        (firstSeries a b q + secondSeries a b q))) :=
    tendsto_const_nhds.mul hinner
  exact hfull.congr' (Eventually.of_forall fun m =>
    (semiLeftExtended_eq h hden hq0 m).symm)

/-! ## The centered Lambert side -/

noncomputable def semiRightTerm (a b q : ℂ) (m n : ℕ) : ℂ :=
  semiNormalization a b q m *
    Chapter02.Entry_2_2_3.leftExtendedTerm
      (semiAlpha a b q m) (semiBeta b q m) (semiGamma a q m) q n

noncomputable def semiFinitePrefactor (a b q : ℂ) (m : ℕ) : ℂ :=
  Upstream.finiteQPoch (-a * q) q m /
    (Upstream.finiteQPoch q q m * qPochhammerInfinity (-q / b) q)

/-- The center and the nonnegative distance from it package the zeroth
positive Lambert term followed by the strictly negative Lambert half. -/
noncomputable def centeredLambertTerm (a b q : ℂ) (k : ℕ) : ℂ :=
  a⁻¹ * b⁻¹ ^ k * q ^ RNotesQseries.triangular k /
    (1 + q ^ k / a)

theorem centeredLambertTerm_zero
    (a b q : ℂ) (ha : a ≠ 0) (hone : 1 + a ≠ 0) :
    centeredLambertTerm a b q 0 = firstLambertTerm a b q 0 := by
  rw [centeredLambertTerm, firstLambertTerm]
  simp only [pow_zero, RNotesQseries.triangular, mul_one, one_mul]
  have hne : a + 1 ≠ 0 := by simpa [add_comm] using hone
  field_simp [ha, hone, hne]
  exact add_comm 1 a

theorem centeredLambertTerm_succ
    (a b q : ℂ) (k : ℕ) :
    centeredLambertTerm a b q (k + 1) = secondLambertTerm a b q k := by
  rfl

theorem centeredLambertTerm_summable
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) :
    Summable (centeredLambertTerm a b q) := by
  have hone := one_add_a_ne_zero h.2.1 hden
  rw [← summable_nat_add_iff 1]
  exact (secondLambertTerm_summable h).congr fun k => by
    simpa using (centeredLambertTerm_succ a b q k).symm

theorem centeredLambertSeries_eq
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) :
    (∑' k : ℕ, centeredLambertTerm a b q k) =
      firstLambertTerm a b q 0 + secondLambertSeries a b q := by
  have hsum := centeredLambertTerm_summable h hden
  rw [← hsum.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one]
  rw [centeredLambertTerm_zero a b q h.2.1 (one_add_a_ne_zero h.2.1 hden)]
  unfold secondLambertSeries
  congr 1

private theorem semiBeta_ne_zero
    {b q : ℂ} (hb : b ≠ 0) (hq : q ≠ 0) (m : ℕ) :
    semiBeta b q m ≠ 0 := by
  unfold semiBeta
  exact div_ne_zero (pow_ne_zero _ (inv_ne_zero hq)) hb

/-- The homogeneous left term of Entry 2.2.3 collapses to a Lambert
denominator once its finite prefix is joined to its shifted infinite tail. -/
theorem semiRightTerm_eq_lambert
    {a b q : ℂ} (h : printedDomain a b q) (hq0 : q ≠ 0)
    (m n : ℕ)
    (hdenCenter : 1 + semiGamma a q m * q ^ n ≠ 0) :
    semiRightTerm a b q m n =
      semiNormalization a b q m *
        (qPochhammerInfinity (-semiGamma a q m) q *
          semiBeta b q m ^ n * q ^ RNotesQseries.triangular n /
          (Upstream.finiteQPoch q q n *
            (1 + semiGamma a q m * q ^ n))) := by
  have hleft := Chapter02.Entry_2_2_3.leftNumerator_eq_literal
    (semiAlpha a b q m) (semiBeta b q m) q n
      (semiBeta_ne_zero h.2.2 hq0 m)
  have hparam :
      (-semiAlpha a b q m * q) / semiBeta b q m =
        -semiGamma a q m := by
    unfold semiAlpha semiBeta semiGamma
    field_simp [h.2.1, h.2.2, hq0]
    rw [show 2 * m + 1 = m + m + 1 by omega, pow_add, pow_add]
    field_simp [hq0]
  rw [hparam] at hleft
  have hsplit0 := qPochhammerInfinity_eq_finite_mul_shift
    (-semiGamma a q m) q h.1 n
  have hsplit1 := qPochhammerInfinity_eq_finite_mul_shift
    ((-semiGamma a q m) * q ^ n) q h.1 1
  have htailParam :
      ((-semiGamma a q m) * q ^ n) * q =
        (-semiGamma a q m * q) * q ^ n := by ring
  rw [pow_one, htailParam] at hsplit1
  have hfactor :
      Upstream.finiteQPoch ((-semiGamma a q m) * q ^ n) q 1 =
        1 + semiGamma a q m * q ^ n := by
    simp [Upstream.finiteQPoch]
  rw [hfactor] at hsplit1
  have hprod :
      qPochhammerInfinity ((-semiGamma a q m * q) * q ^ n) q *
          Upstream.finiteQPoch (-semiGamma a q m) q n =
        qPochhammerInfinity (-semiGamma a q m) q /
          (1 + semiGamma a q m * q ^ n) := by
    apply (eq_div_iff hdenCenter).2
    rw [hsplit0, hsplit1]
    ring
  rw [semiRightTerm, Chapter02.Entry_2_2_3.leftExtendedTerm, hleft]
  rw [show
    qPochhammerInfinity ((-semiGamma a q m * q) * q ^ n) q *
          (Upstream.finiteQPoch (-semiGamma a q m) q n *
            semiBeta b q m ^ n) =
        (qPochhammerInfinity ((-semiGamma a q m * q) * q ^ n) q *
          Upstream.finiteQPoch (-semiGamma a q m) q n) *
            semiBeta b q m ^ n by ring,
    hprod]
  field_simp [finiteEulerPochhammer_ne_zero q h.1 n, hdenCenter]

private theorem centered_positive_denominator
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) (k : ℕ) :
    1 + q ^ k / a ≠ 0 := by
  cases k with
  | zero =>
      have hone := one_add_a_ne_zero h.2.1 hden
      have heq : 1 + 1 / a = (1 + a) / a := by
        field_simp [h.2.1]
        ring
      simp only [pow_zero]
      rw [heq]
      exact div_ne_zero hone h.2.1
  | succ k =>
      simpa [Nat.succ_eq_add_one] using hden.2.2.2.1 k

/-- The tail at and to the right of the center is the zeroth positive
Lambert term followed by the negative Lambert half, with one Euler-block
correction that tends to one. -/
theorem semiRightTerm_natAdd
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) (hq0 : q ≠ 0)
    (m k : ℕ) :
    semiRightTerm a b q m (m + k) =
      semiFinitePrefactor a b q m * (1 + a) *
        centeredLambertTerm a b q k /
          Upstream.finiteQPoch (q ^ (m + 1)) q k := by
  have ha := h.2.1
  have hb := h.2.2
  have hcenter :
      semiGamma a q m * q ^ (m + k) = q ^ k / a := by
    unfold semiGamma
    rw [pow_add]
    have hc : q⁻¹ ^ m * q ^ m = 1 := by
      rw [inv_pow]
      field_simp [hq0]
    calc
      q⁻¹ ^ m / a * (q ^ m * q ^ k) =
          (q⁻¹ ^ m * q ^ m) * q ^ k / a := by ring
      _ = q ^ k / a := by rw [hc, one_mul]
  have hdenCenter : 1 + semiGamma a q m * q ^ (m + k) ≠ 0 := by
    rw [hcenter]
    exact centered_positive_denominator h hden k
  rw [semiRightTerm_eq_lambert h hq0 m (m + k) hdenCenter,
    hcenter]
  have hgammaShift : (-semiGamma a q m) * q ^ m = -1 / a := by
    unfold semiGamma
    field_simp [ha, hq0]
    rw [one_div, inv_pow]
    field_simp [hq0]
  have hsplitGamma := qPochhammerInfinity_eq_finite_mul_shift
    (-semiGamma a q m) q h.1 m
  rw [hgammaShift] at hsplitGamma
  have hsplitA := qPochhammerInfinity_eq_finite_mul_shift
    (-1 / a) q h.1 1
  have hAshift : (-1 / a) * q = -q / a := by ring
  rw [pow_one, hAshift] at hsplitA
  have hAfirst : Upstream.finiteQPoch (-1 / a) q 1 = 1 + 1 / a := by
    simp [Upstream.finiteQPoch]
    ring
  rw [hAfirst] at hsplitA
  rw [hsplitGamma, hsplitA]
  have hEulerAdd := finiteQPoch_add q q m k
  have hEulerParam : q * q ^ m = q ^ (m + 1) := by rw [pow_succ']
  rw [hEulerParam] at hEulerAdd
  rw [hEulerAdd]
  have hrev := semi_reversal a q ha hq0 m
  have htri :
      m ^ 2 + RNotesQseries.triangular (m + k) =
        m * (m + k) + RNotesQseries.triangular m +
          RNotesQseries.triangular k := by
    rw [Chapter01.Entry_1_7_1.triangular_add]
    ring
  have hscalarRight :
      (a * b) ^ m * q ^ (m ^ 2) * semiBeta b q m ^ (m + k) *
          q ^ RNotesQseries.triangular (m + k) =
        a ^ m * q ^ RNotesQseries.triangular m * b⁻¹ ^ k *
          q ^ RNotesQseries.triangular k := by
    have hbpow : b ^ m / b ^ (m + k) = b⁻¹ ^ k := by
      rw [pow_add, inv_pow]
      field_simp [hb]
    have hqpow :
        q ^ (m ^ 2) * q⁻¹ ^ (m * (m + k)) *
            q ^ RNotesQseries.triangular (m + k) =
          q ^ RNotesQseries.triangular m *
            q ^ RNotesQseries.triangular k := by
      calc
        q ^ (m ^ 2) * q⁻¹ ^ (m * (m + k)) *
              q ^ RNotesQseries.triangular (m + k) =
            q⁻¹ ^ (m * (m + k)) *
              q ^ (m ^ 2 + RNotesQseries.triangular (m + k)) := by
                rw [pow_add]
                ring
        _ = q⁻¹ ^ (m * (m + k)) *
              q ^ (m * (m + k) + RNotesQseries.triangular m +
                RNotesQseries.triangular k) := by rw [htri]
        _ = (q⁻¹ ^ (m * (m + k)) * q ^ (m * (m + k))) *
              (q ^ RNotesQseries.triangular m *
                q ^ RNotesQseries.triangular k) := by
                rw [pow_add, pow_add]
                ring
        _ = q ^ RNotesQseries.triangular m *
              q ^ RNotesQseries.triangular k := by
                rw [inv_pow]
                field_simp [hq0]
    unfold semiBeta
    rw [div_pow, ← pow_mul]
    calc
      (a * b) ^ m * q ^ m ^ 2 *
            (q⁻¹ ^ (m * (m + k)) / b ^ (m + k)) *
            q ^ RNotesQseries.triangular (m + k) =
          a ^ m * (b ^ m / b ^ (m + k)) *
            (q ^ (m ^ 2) * q⁻¹ ^ (m * (m + k)) *
              q ^ RNotesQseries.triangular (m + k)) := by
                rw [mul_pow]
                ring
      _ = a ^ m * q ^ RNotesQseries.triangular m * b⁻¹ ^ k *
            q ^ RNotesQseries.triangular k := by rw [hbpow, hqpow]; ring
  have hcore :
      (a * b) ^ m * q ^ (m ^ 2) *
          Upstream.finiteQPoch (-semiGamma a q m) q m *
          semiBeta b q m ^ (m + k) *
          q ^ RNotesQseries.triangular (m + k) =
        Upstream.finiteQPoch (-a * q) q m * b⁻¹ ^ k *
          q ^ RNotesQseries.triangular k := by
    have hgamma : -semiGamma a q m = -q⁻¹ ^ m / a := by
      unfold semiGamma
      ring
    rw [hgamma]
    calc
      (a * b) ^ m * q ^ m ^ 2 *
            Upstream.finiteQPoch (-q⁻¹ ^ m / a) q m *
            semiBeta b q m ^ (m + k) *
            q ^ RNotesQseries.triangular (m + k) =
          Upstream.finiteQPoch (-q⁻¹ ^ m / a) q m *
            ((a * b) ^ m * q ^ m ^ 2 * semiBeta b q m ^ (m + k) *
              q ^ RNotesQseries.triangular (m + k)) := by ring
      _ = Upstream.finiteQPoch (-q⁻¹ ^ m / a) q m *
            (a ^ m * q ^ RNotesQseries.triangular m * b⁻¹ ^ k *
              q ^ RNotesQseries.triangular k) := by rw [hscalarRight]
      _ = Upstream.finiteQPoch (-a * q) q m * b⁻¹ ^ k *
            q ^ RNotesQseries.triangular k := by rw [← hrev]; ring
  rw [semiNormalization, semiFinitePrefactor, centeredLambertTerm]
  have hAinf := neg_q_div_a_infinity_ne_zero h hden
  have hBinf := hden.2.2.2.2
  have hEulerM := finiteEulerPochhammer_ne_zero q h.1 m
  have hEulerShift : Upstream.finiteQPoch (q ^ (m + 1)) q k ≠ 0 := by
    have hall := finiteEulerPochhammer_ne_zero q h.1 (m + k)
    rw [hEulerAdd] at hall
    exact right_ne_zero_of_mul hall
  have hcenterDen := centered_positive_denominator h hden k
  have hAinfNorm : qPochhammerInfinity (-(q * a⁻¹)) q ≠ 0 := by
    convert hAinf using 1 <;> (try rfl) <;> field_simp [ha]
  have hBinfNorm : qPochhammerInfinity (-(q * b⁻¹)) q ≠ 0 := by
    convert hBinf using 1 <;> (try rfl) <;> field_simp [hb]
  have hAinfParenPos : qPochhammerInfinity (-(q / a)) q ≠ 0 := by
    convert hAinf using 1 <;> (try rfl) <;> ring
  have hBinfParenPos : qPochhammerInfinity (-(q / b)) q ≠ 0 := by
    convert hBinf using 1 <;> (try rfl) <;> ring
  have hak : a + q ^ k ≠ 0 := by
    have heq : a + q ^ k = a * (1 + q ^ k / a) := by
      field_simp [ha]
    rw [heq]
    exact mul_ne_zero ha hcenterDen
  have hD2 :
      a * qPochhammerInfinity (-(q * b⁻¹)) q +
          q ^ k * qPochhammerInfinity (-(q * b⁻¹)) q ≠ 0 := by
    rw [← add_mul]
    exact mul_ne_zero hak hBinfNorm
  have hD1 :
      a * qPochhammerInfinity (-(q * a⁻¹)) q *
            qPochhammerInfinity (-(q * b⁻¹)) q +
          q ^ k * qPochhammerInfinity (-(q * a⁻¹)) q *
            qPochhammerInfinity (-(q * b⁻¹)) q ≠ 0 := by
    have heq :
        a * qPochhammerInfinity (-(q * a⁻¹)) q *
              qPochhammerInfinity (-(q * b⁻¹)) q +
            q ^ k * qPochhammerInfinity (-(q * a⁻¹)) q *
              qPochhammerInfinity (-(q * b⁻¹)) q =
          qPochhammerInfinity (-(q * a⁻¹)) q *
            (a * qPochhammerInfinity (-(q * b⁻¹)) q +
              q ^ k * qPochhammerInfinity (-(q * b⁻¹)) q) := by ring
    rw [heq]
    exact mul_ne_zero hAinfNorm hD2
  field_simp [ha, hb, hq0, hAinf, hBinf, hEulerM, hEulerShift,
    hcenterDen, hAinfNorm, hBinfNorm, hD1, hD2]
  ring_nf at hcore ⊢
  have hacore := congrArg (fun z : ℂ => a * z) hcore
  ring_nf at hacore
  rw [hacore, hcore]

/-- A term strictly left of the center is a positive Lambert term.  The
finite Euler block is the reciprocal correction to the one on the other
half and again tends to one at every fixed distance. -/
theorem semiRightTerm_add_left
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) (hq0 : q ≠ 0)
    (N r : ℕ) :
    semiRightTerm a b q (N + (r + 1)) N =
      semiFinitePrefactor a b q (N + (r + 1)) * (1 + a) *
        firstLambertTerm a b q (r + 1) *
          Upstream.finiteQPoch (q ^ (N + 1)) q (r + 1) := by
  have ha := h.2.1
  have hb := h.2.2
  let s : ℕ := r + 1
  let M : ℕ := N + s
  have hs0 : s ≠ 0 := by simp [s]
  have hcenter : semiGamma a q M * q ^ N = q⁻¹ ^ s / a := by
    unfold semiGamma
    dsimp only [M]
    rw [pow_add, inv_pow]
    have hc : (q ^ N)⁻¹ * q ^ N = 1 := by
      exact inv_mul_cancel₀ (pow_ne_zero N hq0)
    calc
      ((q ^ N)⁻¹ * q⁻¹ ^ s) / a * q ^ N =
          ((q ^ N)⁻¹ * q ^ N) * q⁻¹ ^ s / a := by ring
      _ = q⁻¹ ^ s / a := by rw [hc, one_mul]
  have hsourceDen : 1 + a * q ^ s ≠ 0 := hden.2.2.1 s
  have hdenCenter : 1 + semiGamma a q M * q ^ N ≠ 0 := by
    rw [hcenter]
    intro hz
    apply hsourceDen
    have hpow := pow_ne_zero s hq0
    have heq :
        (1 + q⁻¹ ^ s / a) * (a * q ^ s) = 1 + a * q ^ s := by
      rw [inv_pow]
      field_simp [ha, hpow]
      ring
    rw [← heq, hz, zero_mul]
  rw [semiRightTerm_eq_lambert h hq0 M N hdenCenter, hcenter]
  have hgammaShift : (-semiGamma a q M) * q ^ M = -1 / a := by
    unfold semiGamma
    field_simp [ha, hq0]
    rw [one_div, inv_pow]
    field_simp [hq0]
  have hsplitGamma := qPochhammerInfinity_eq_finite_mul_shift
    (-semiGamma a q M) q h.1 M
  rw [hgammaShift] at hsplitGamma
  have hsplitA := qPochhammerInfinity_eq_finite_mul_shift
    (-1 / a) q h.1 1
  have hAshift : (-1 / a) * q = -q / a := by ring
  rw [pow_one, hAshift] at hsplitA
  have hAfirst : Upstream.finiteQPoch (-1 / a) q 1 = 1 + 1 / a := by
    simp [Upstream.finiteQPoch]
    ring
  rw [hAfirst] at hsplitA
  rw [hsplitGamma, hsplitA]
  have hEulerAdd := finiteQPoch_add q q N s
  have hEulerParam : q * q ^ N = q ^ (N + 1) := by rw [pow_succ']
  rw [hEulerParam] at hEulerAdd
  have hrev := semi_reversal a q ha hq0 M
  have htriNeg :
      M ^ 2 + RNotesQseries.triangular N =
        M * N + RNotesQseries.triangular M +
          RNotesQseries.triangular r := by
    dsimp only [M, s]
    rw [Chapter01.Entry_1_7_1.triangular_add,
      RNotesQseries.triangular_succ]
    have htwo := RNotesQseries.two_mul_triangular r
    nlinarith
  have hscalarNeg :
      (a * b) ^ M * q ^ (M ^ 2) * semiBeta b q M ^ N *
          q ^ RNotesQseries.triangular N =
        a ^ M * q ^ RNotesQseries.triangular M * b ^ s *
          q ^ RNotesQseries.triangular r := by
    have hbpow : b ^ M / b ^ N = b ^ s := by
      dsimp only [M]
      rw [pow_add]
      field_simp [hb]
    have hqpow :
        q ^ (M ^ 2) * q⁻¹ ^ (M * N) *
            q ^ RNotesQseries.triangular N =
          q ^ RNotesQseries.triangular M *
            q ^ RNotesQseries.triangular r := by
      calc
        q ^ (M ^ 2) * q⁻¹ ^ (M * N) *
              q ^ RNotesQseries.triangular N =
            q⁻¹ ^ (M * N) *
              q ^ (M ^ 2 + RNotesQseries.triangular N) := by
                rw [pow_add]
                ring
        _ = q⁻¹ ^ (M * N) *
              q ^ (M * N + RNotesQseries.triangular M +
                RNotesQseries.triangular r) := by rw [htriNeg]
        _ = (q⁻¹ ^ (M * N) * q ^ (M * N)) *
              (q ^ RNotesQseries.triangular M *
                q ^ RNotesQseries.triangular r) := by
                rw [pow_add, pow_add]
                ring
        _ = q ^ RNotesQseries.triangular M *
              q ^ RNotesQseries.triangular r := by
                rw [inv_pow]
                field_simp [hq0]
    unfold semiBeta
    rw [div_pow, ← pow_mul]
    calc
      (a * b) ^ M * q ^ M ^ 2 * (q⁻¹ ^ (M * N) / b ^ N) *
            q ^ RNotesQseries.triangular N =
          a ^ M * (b ^ M / b ^ N) *
            (q ^ (M ^ 2) * q⁻¹ ^ (M * N) *
              q ^ RNotesQseries.triangular N) := by
                rw [mul_pow]
                ring
      _ = a ^ M * q ^ RNotesQseries.triangular M * b ^ s *
            q ^ RNotesQseries.triangular r := by rw [hbpow, hqpow]; ring
  have hcoreNeg :
      (a * b) ^ M * q ^ (M ^ 2) *
          Upstream.finiteQPoch (-semiGamma a q M) q M *
          semiBeta b q M ^ N * q ^ RNotesQseries.triangular N =
        Upstream.finiteQPoch (-a * q) q M * b ^ s *
          q ^ RNotesQseries.triangular r := by
    have hgamma : -semiGamma a q M = -q⁻¹ ^ M / a := by
      unfold semiGamma
      ring
    rw [hgamma]
    calc
      _ = Upstream.finiteQPoch (-q⁻¹ ^ M / a) q M *
            ((a * b) ^ M * q ^ (M ^ 2) * semiBeta b q M ^ N *
              q ^ RNotesQseries.triangular N) := by ring
      _ = Upstream.finiteQPoch (-q⁻¹ ^ M / a) q M *
            (a ^ M * q ^ RNotesQseries.triangular M * b ^ s *
              q ^ RNotesQseries.triangular r) := by rw [hscalarNeg]
      _ = Upstream.finiteQPoch (-a * q) q M * b ^ s *
            q ^ RNotesQseries.triangular r := by rw [← hrev]; ring
  have hratio :
      (1 + 1 / a) / (1 + q⁻¹ ^ s / a) =
        (1 + a) * q ^ s / (1 + a * q ^ s) := by
    have hpow := pow_ne_zero s hq0
    have hnum : 1 + 1 / a = (1 + a) / a := by
      field_simp [ha]
      ring
    have hdenEq :
        1 + q⁻¹ ^ s / a = (1 + a * q ^ s) / (a * q ^ s) := by
      rw [inv_pow]
      field_simp [ha, hpow]
      ring
    rw [hnum, hdenEq]
    field_simp [ha, hpow, hsourceDen]
  rw [semiNormalization, semiFinitePrefactor, firstLambertTerm,
    hEulerAdd]
  have hAinf := neg_q_div_a_infinity_ne_zero h hden
  have hBinf := hden.2.2.2.2
  have hEulerN := finiteEulerPochhammer_ne_zero q h.1 N
  have hEulerBlock : Upstream.finiteQPoch (q ^ (N + 1)) q s ≠ 0 :=
    right_ne_zero_of_mul (by
      rw [← hEulerAdd]
      exact finiteEulerPochhammer_ne_zero q h.1 M)
  have hAinfNorm : qPochhammerInfinity (-(q * a⁻¹)) q ≠ 0 := by
    convert hAinf using 1 <;> (try rfl) <;> field_simp [ha]
  have hBinfNorm : qPochhammerInfinity (-(q * b⁻¹)) q ≠ 0 := by
    convert hBinf using 1 <;> (try rfl) <;> field_simp [hb]
  have hnegSum : a + q⁻¹ ^ s ≠ 0 := by
    have heq : a + q⁻¹ ^ s = a * (1 + q⁻¹ ^ s / a) := by
      field_simp [ha]
    rw [heq]
    have : 1 + q⁻¹ ^ s / a ≠ 0 := by
      simpa [hcenter] using hdenCenter
    exact mul_ne_zero ha this
  have hDneg :
      a * qPochhammerInfinity (-(q * a⁻¹)) q *
            qPochhammerInfinity (-(q * b⁻¹)) q +
          q⁻¹ ^ s * qPochhammerInfinity (-(q * a⁻¹)) q *
            qPochhammerInfinity (-(q * b⁻¹)) q ≠ 0 := by
    have heq :
        a * qPochhammerInfinity (-(q * a⁻¹)) q *
              qPochhammerInfinity (-(q * b⁻¹)) q +
            q⁻¹ ^ s * qPochhammerInfinity (-(q * a⁻¹)) q *
              qPochhammerInfinity (-(q * b⁻¹)) q =
          (a + q⁻¹ ^ s) * qPochhammerInfinity (-(q * a⁻¹)) q *
            qPochhammerInfinity (-(q * b⁻¹)) q := by ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero hnegSum hAinfNorm) hBinfNorm
  have hDpos :
      a * q * q ^ r * qPochhammerInfinity (-(q * b⁻¹)) q +
          qPochhammerInfinity (-(q * b⁻¹)) q ≠ 0 := by
    have heq :
        a * q * q ^ r * qPochhammerInfinity (-(q * b⁻¹)) q +
            qPochhammerInfinity (-(q * b⁻¹)) q =
          (1 + a * q ^ s) * qPochhammerInfinity (-(q * b⁻¹)) q := by
      dsimp only [s]
      rw [pow_succ']
      ring
    rw [heq]
    exact mul_ne_zero hsourceDen hBinfNorm
  field_simp [ha, hb, hq0, hAinf, hBinf, hEulerN, hEulerBlock,
    hdenCenter, hsourceDen, hAinfNorm, hBinfNorm, hDneg, hDpos]
  ring_nf at hcoreNeg hratio ⊢
  have hacoreNeg := congrArg (fun z : ℂ => a * z) hcoreNeg
  ring_nf at hacoreNeg
  rw [hacoreNeg, hcoreNeg]
  field_simp [hAinfNorm, hBinfNorm, hDneg, hDpos]
  have hAinfParen : qPochhammerInfinity (-(q / a)) q ≠ 0 := by
    convert hAinf using 1 <;> (try rfl) <;> ring
  have hBinfParen : qPochhammerInfinity (-(q / b)) q ≠ 0 := by
    convert hBinf using 1 <;> (try rfl) <;> ring
  have hnegOne : a + (1 / q) ^ s ≠ 0 := by
    simpa [one_div] using hnegSum
  have hposOne : a * q * q ^ r + 1 ≠ 0 := by
    have heq : a * q * q ^ r + 1 = 1 + a * q ^ s := by
      dsimp only [s]
      rw [pow_succ']
      ring
    rw [heq]
    exact hsourceDen
  field_simp [hAinfParen, hBinfParen, hnegOne, hposOne]
  dsimp only [M, s] at *
  rw [show 1 + r = r + 1 by omega,
    show 1 + N + r = N + (r + 1) by omega]
  rw [RNotesQseries.triangular_succ]
  rw [pow_succ b,
    pow_add q (RNotesQseries.triangular r) r.succ,
    pow_succ q r]
  rw [one_div, inv_pow]
  field_simp [hq0]
  ring

/-! ## Tannery limits for the two Lambert half-kernels -/

/-- The right half of the centered Lambert kernel, with its finite Euler
correction still present at radius `m`. -/
noncomputable def positiveLambertRadiusTerm
    (a b q : ℂ) (m k : ℕ) : ℂ :=
  centeredLambertTerm a b q k /
    Upstream.finiteQPoch (q ^ (m + 1)) q k

/-- The reflected left half of the centered Lambert kernel, extended by zero
outside the radius.  This is the form to which Tannery's theorem applies. -/
noncomputable def negativeLambertRadiusTerm
    (a b q : ℂ) (m r : ℕ) : ℂ :=
  if r < m then
    firstLambertTerm a b q (r + 1) *
      Upstream.finiteQPoch (q ^ (m - r)) q (r + 1)
  else 0

theorem tendsto_positiveLambertRadiusTerm
    {a b q : ℂ} (h : printedDomain a b q) (k : ℕ) :
    Tendsto (fun m : ℕ => positiveLambertRadiusTerm a b q m k)
      atTop (nhds (centeredLambertTerm a b q k)) := by
  have hp := tendsto_finiteQPoch_parameter_qpow q q h.1 k
  have hpinv := hp.inv₀ one_ne_zero
  have ht := hpinv.const_mul (centeredLambertTerm a b q k)
  simpa [positiveLambertRadiusTerm, div_eq_mul_inv, pow_succ'] using ht

theorem tendsto_positiveLambertRadiusSeries
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) :
    Tendsto (fun m : ℕ => ∑' k : ℕ,
        positiveLambertRadiusTerm a b q m k)
      atTop (nhds (∑' k : ℕ, centeredLambertTerm a b q k)) := by
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q q h.1
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q h.1
      (eulerPochhammerInfinity_ne_zero q h.1)
  have hC₁0 : 0 ≤ C₁ := by
    have hC₁1 : (1 : ℝ) ≤ C₁ := by simpa using hC₁ 0
    exact zero_le_one.trans hC₁1
  have hC₂0 : 0 ≤ C₂ := by
    have hC₂1 : (1 : ℝ) ≤ C₂ := by simpa using hC₂ 0
    exact zero_le_one.trans hC₂1
  have hbound : Summable (fun k : ℕ =>
      (C₁ * C₂) * ‖centeredLambertTerm a b q k‖) :=
    (centeredLambertTerm_summable h hden).norm.mul_left (C₁ * C₂)
  have hdominated :
      ∀ᶠ m : ℕ in atTop, ∀ k : ℕ,
        ‖positiveLambertRadiusTerm a b q m k‖ ≤
          (C₁ * C₂) * ‖centeredLambertTerm a b q k‖ := by
    apply Eventually.of_forall
    intro m k
    have hsplit := finiteQPoch_add q q m k
    have hparam : q * q ^ m = q ^ (m + 1) := by rw [pow_succ']
    rw [hparam] at hsplit
    have hm := finiteEulerPochhammer_ne_zero q h.1 m
    have hmk := finiteEulerPochhammer_ne_zero q h.1 (m + k)
    have hblock : Upstream.finiteQPoch (q ^ (m + 1)) q k ≠ 0 := by
      apply right_ne_zero_of_mul
      rw [← hsplit]
      exact hmk
    have hinv :
        (Upstream.finiteQPoch (q ^ (m + 1)) q k)⁻¹ =
          Upstream.finiteQPoch q q m *
            (Upstream.finiteQPoch q q (m + k))⁻¹ := by
      field_simp [hm, hmk, hblock]
      simpa [mul_comm] using hsplit
    rw [positiveLambertRadiusTerm, div_eq_mul_inv, hinv,
      norm_mul, norm_mul]
    calc
      ‖centeredLambertTerm a b q k‖ *
            (‖Upstream.finiteQPoch q q m‖ *
              ‖(Upstream.finiteQPoch q q (m + k))⁻¹‖) ≤
          ‖centeredLambertTerm a b q k‖ * (C₁ * C₂) := by
            gcongr
            · exact hC₁ m
            · exact hC₂ (m + k)
      _ = (C₁ * C₂) * ‖centeredLambertTerm a b q k‖ := by ring
  exact tendsto_tsum_of_dominated_convergence hbound
    (tendsto_positiveLambertRadiusTerm h) hdominated

theorem tendsto_negativeLambertRadiusTerm
    {a b q : ℂ} (h : printedDomain a b q) (r : ℕ) :
    Tendsto (fun m : ℕ => negativeLambertRadiusTerm a b q m r)
      atTop (nhds (firstLambertTerm a b q (r + 1))) := by
  have hp := (tendsto_finiteQPoch_parameter_qpow 1 q h.1 (r + 1)).comp
    (Filter.tendsto_sub_atTop_nat r)
  have ht := hp.const_mul (firstLambertTerm a b q (r + 1))
  have ht' : Tendsto
      (fun m : ℕ => firstLambertTerm a b q (r + 1) *
        Upstream.finiteQPoch (q ^ (m - r)) q (r + 1))
      atTop (nhds (firstLambertTerm a b q (r + 1))) := by
    simpa using ht
  apply ht'.congr'
  filter_upwards [Filter.eventually_gt_atTop r] with m hm
  simp [negativeLambertRadiusTerm, hm]

theorem tendsto_negativeLambertRadiusSeries
    {a b q : ℂ} (h : printedDomain a b q) :
    Tendsto (fun m : ℕ => ∑' r : ℕ,
        negativeLambertRadiusTerm a b q m r)
      atTop (nhds (∑' r : ℕ, firstLambertTerm a b q (r + 1))) := by
  obtain ⟨C, hC⟩ :=
    Chapter01.Entry_1_7_1.exists_pochDiskMajorant_bound 1 q 1 h.1
  have hC0 : 0 ≤ C := by
    have hC1 : (1 : ℝ) ≤ C := by
      simpa [Chapter01.Entry_1_7_1.pochDiskMajorant] using hC 0
    exact zero_le_one.trans hC1
  have hshift : Summable (fun r : ℕ =>
      firstLambertTerm a b q (r + 1)) :=
    (summable_nat_add_iff 1).mpr (firstLambertTerm_summable h)
  have hbound : Summable (fun r : ℕ =>
      C * ‖firstLambertTerm a b q (r + 1)‖) :=
    hshift.norm.mul_left C
  have hdominated :
      ∀ᶠ m : ℕ in atTop, ∀ r : ℕ,
        ‖negativeLambertRadiusTerm a b q m r‖ ≤
          C * ‖firstLambertTerm a b q (r + 1)‖ := by
    apply Eventually.of_forall
    intro m r
    by_cases hr : r < m
    · have hqpow : ‖q ^ (m - r)‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) h.1.le
      have hfinite :=
        Chapter01.Entry_1_7_1.norm_finiteQPoch_le_pochDiskMajorant
          1 q (q ^ (m - r)) 1 (by norm_num) hqpow (r + 1)
      rw [negativeLambertRadiusTerm, if_pos hr, norm_mul]
      calc
        ‖firstLambertTerm a b q (r + 1)‖ *
              ‖Upstream.finiteQPoch (q ^ (m - r)) q (r + 1)‖ ≤
            ‖firstLambertTerm a b q (r + 1)‖ *
              Chapter01.Entry_1_7_1.pochDiskMajorant 1 q 1 (r + 1) := by
                gcongr
                simpa using hfinite
        _ ≤ ‖firstLambertTerm a b q (r + 1)‖ * C := by
              gcongr
              exact hC (r + 1)
        _ = C * ‖firstLambertTerm a b q (r + 1)‖ := by ring
    · rw [negativeLambertRadiusTerm, if_neg hr, norm_zero]
      exact mul_nonneg hC0 (norm_nonneg _)
  exact tendsto_tsum_of_dominated_convergence hbound
    (tendsto_negativeLambertRadiusTerm h) hdominated

theorem shiftedFirstLambertSeries_eq
    {a b q : ℂ} (h : printedDomain a b q) :
    (∑' r : ℕ, firstLambertTerm a b q (r + 1)) =
      firstLambertSeries a b q - firstLambertTerm a b q 0 := by
  have hsum := firstLambertTerm_summable h
  have hsplit := hsum.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one] at hsplit
  unfold firstLambertSeries
  linear_combination hsplit

theorem positiveLambertRadiusTerm_summable
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) (m : ℕ) :
    Summable (positiveLambertRadiusTerm a b q m) := by
  have hparam : ‖q ^ (m + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h.1 (by omega)
  have hinf : qPochhammerInfinity (q ^ (m + 1)) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ (m + 1)) q hparam h.1
  obtain ⟨C, hC⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ (m + 1)) q h.1 hinf
  have hmajor : Summable (fun k : ℕ =>
      C * ‖centeredLambertTerm a b q k‖) :=
    (centeredLambertTerm_summable h hden).norm.mul_left C
  apply hmajor.of_norm_bounded
  intro k
  rw [positiveLambertRadiusTerm, div_eq_mul_inv, norm_mul]
  calc
    ‖centeredLambertTerm a b q k‖ *
          ‖(Upstream.finiteQPoch (q ^ (m + 1)) q k)⁻¹‖ ≤
        ‖centeredLambertTerm a b q k‖ * C := by
          gcongr
          exact hC k
    _ = C * ‖centeredLambertTerm a b q k‖ := by ring

theorem semiRightTerm_summable
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) (hq0 : q ≠ 0) (m : ℕ) :
    Summable (semiRightTerm a b q m) := by
  have htail : Summable
      (fun k : ℕ => semiRightTerm a b q m (k + m)) := by
    apply ((positiveLambertRadiusTerm_summable h hden m).mul_left
      (semiFinitePrefactor a b q m * (1 + a))).congr
    intro k
    rw [Nat.add_comm, semiRightTerm_natAdd h hden hq0]
    rw [positiveLambertRadiusTerm]
    ring
  exact (summable_nat_add_iff m).mp htail

/-- Exact fixed-radius assembly of the Lambert side into its two Tannery
families. -/
theorem semiRightExtended_eq
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) (hq0 : q ≠ 0) (m : ℕ) :
    semiRightExtended a b q m =
      semiFinitePrefactor a b q m * (1 + a) *
        ((∑' r : ℕ, negativeLambertRadiusTerm a b q m r) +
          ∑' k : ℕ, positiveLambertRadiusTerm a b q m k) := by
  have hsum := semiRightTerm_summable h hden hq0 m
  have hnegativeFinite :
      (∑' r : ℕ, negativeLambertRadiusTerm a b q m r) =
        ∑ r ∈ Finset.range m,
          firstLambertTerm a b q (r + 1) *
            Upstream.finiteQPoch (q ^ (m - r)) q (r + 1) := by
    rw [tsum_eq_sum (s := Finset.range m)]
    · apply Finset.sum_congr rfl
      intro r hr
      rw [negativeLambertRadiusTerm, if_pos (Finset.mem_range.mp hr)]
    · intro r hr
      rw [negativeLambertRadiusTerm, if_neg]
      simpa [Finset.mem_range] using hr
  have hprefix :
      (∑ n ∈ Finset.range m, semiRightTerm a b q m n) =
        semiFinitePrefactor a b q m * (1 + a) *
          ∑' r : ℕ, negativeLambertRadiusTerm a b q m r := by
    rw [hnegativeFinite, ← Finset.sum_range_reflect
      (fun n => semiRightTerm a b q m n) m]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hrm : r < m := Finset.mem_range.mp hr
    have hadd : m - 1 - r + (r + 1) = m := by omega
    have hsub : m - 1 - r + 1 = m - r := by omega
    simpa [hadd, hsub, mul_assoc] using
      semiRightTerm_add_left h hden hq0 (m - 1 - r) r
  have htail :
      (∑' k : ℕ, semiRightTerm a b q m (k + m)) =
        semiFinitePrefactor a b q m * (1 + a) *
          ∑' k : ℕ, positiveLambertRadiusTerm a b q m k := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [Nat.add_comm, semiRightTerm_natAdd h hden hq0]
    rw [positiveLambertRadiusTerm]
    ring
  rw [semiRightExtended, Chapter02.Entry_2_2_3.leftExtendedSeries,
    ← tsum_mul_left]
  change (∑' n : ℕ, semiRightTerm a b q m n) = _
  rw [← hsum.sum_add_tsum_nat_add m, hprefix, htail]
  ring

theorem tendsto_semiFinitePrefactor
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) :
    Tendsto (fun m : ℕ => semiFinitePrefactor a b q m)
      atTop (nhds (sourcePrefactor a b q)) := by
  have hEulerInf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q h.1
  have hdenInf :
      qPochhammerInfinity q q * qPochhammerInfinity (-q / b) q ≠ 0 :=
    mul_ne_zero hEulerInf hden.2.2.2.2
  have ht := (tendsto_finiteQPoch_atTop (-a * q) q h.1).div
    ((tendsto_finiteQPoch_atTop q q h.1).mul_const
      (qPochhammerInfinity (-q / b) q)) hdenInf
  first | exact ht | (have hsimpa_aux := ht; simp [semiFinitePrefactor, sourcePrefactor] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := ht; simp [semiFinitePrefactor, sourcePrefactor] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta semiFinitePrefactor; simpa [semiFinitePrefactor, sourcePrefactor] using ht) | (delta sourcePrefactor; simpa [semiFinitePrefactor, sourcePrefactor] using ht) | simpa [semiFinitePrefactor, sourcePrefactor] using ht

theorem tendsto_lambertRadiusSum
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) :
    Tendsto
      (fun m : ℕ =>
        (∑' r : ℕ, negativeLambertRadiusTerm a b q m r) +
          ∑' k : ℕ, positiveLambertRadiusTerm a b q m k)
      atTop
      (nhds (firstLambertSeries a b q + secondLambertSeries a b q)) := by
  have ht := (tendsto_negativeLambertRadiusSeries h).add
    (tendsto_positiveLambertRadiusSeries h hden)
  convert ht using 1 <;> (try rfl)
  rw [shiftedFirstLambertSeries_eq h, centeredLambertSeries_eq h hden]
  ring

theorem tendsto_semiRightExtended
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) (hq0 : q ≠ 0) :
    Tendsto (fun m : ℕ => semiRightExtended a b q m) atTop
      (nhds (sourcePrefactor a b q * (1 + a) *
        (firstLambertSeries a b q + secondLambertSeries a b q))) := by
  have hp := (tendsto_semiFinitePrefactor h hden).mul_const (1 + a)
  have ht := hp.mul (tendsto_lambertRadiusSum h hden)
  apply ht.congr'
  exact Eventually.of_forall fun m => (semiRightExtended_eq h hden hq0 m).symm

/-- Ramanujan's equation (3.4.11) on its corrected regular locus.  The
`q=0` endpoint is direct; elsewhere the semi-finite specialization of Entry
2.2.3 converges to the two sides and equality follows by uniqueness of
limits. -/
theorem regularLocusIdentity
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) :
    statement a b q := by
  by_cases hq0 : q = 0
  · subst q
    exact statement_zero h.2.1 (one_add_a_ne_zero h.2.1 hden)
  · have hleft := tendsto_semiLeftExtended h hden hq0
    have hright := tendsto_semiRightExtended h hden hq0
    have hright' : Tendsto (fun m : ℕ => semiLeftExtended a b q m) atTop
        (nhds (sourcePrefactor a b q * (1 + a) *
          (firstLambertSeries a b q + secondLambertSeries a b q))) := by
      apply hright.congr'
      exact Eventually.of_forall fun m =>
        (semiExtended_identity a b q m h.1).symm
    have hlimits := tendsto_nhds_unique hleft hright'
    have hone := one_add_a_ne_zero h.2.1 hden
    unfold statement
    apply mul_left_cancel₀ hone
    calc
      (1 + a) * (firstSeries a b q + secondSeries a b q) =
          sourcePrefactor a b q * (1 + a) *
            (firstLambertSeries a b q + secondLambertSeries a b q) :=
        hlimits
      _ = (1 + a) *
          (sourcePrefactor a b q *
            (firstLambertSeries a b q + secondLambertSeries a b q)) := by
        ring

end RNotes.PartII.Chapter03.Entry_3_4_7


