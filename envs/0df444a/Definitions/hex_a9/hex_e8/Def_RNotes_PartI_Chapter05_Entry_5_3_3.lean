-- Prove2me | Definitions.hex_a9.hex_e8.Def_RNotes_PartI_Chapter05_Entry_5_3_3
-- name    : RNotes_PartI_Chapter05_Entry_5_3_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T15:34:01.050682+00:00
-- url     : https://prove2.me/theorems/a9e824b9-2b86-54fd-9565-4660e26f9954
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.Entry_5_3_3
-- statement:
--   Support module `RNotes.PartI.Chapter05.Entry_5_3_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.Entry_5_3_3 of the rnote repository at 1c2af71d.

import Definitions.hex_da.hex_c9.Def_RNotes_PartI_Chapter05_Entry_5_3_1

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 5.3.3 (Lost Notebook p. 57)

Source: Andrews–Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 136,
one-based PDF page 144.  `A_n(a)` (with `A_{-1} = 1`, `A_{-2} = 0`) is as in
Entry 5.3.1.

*Entry 5.3.3.* Let `A(a) := lim_{n→∞} A_n(a)`.  If `q^n = 1`, where `q` is
primitive, then
`A_{n-1}(a) + a A_{n-3}(aq) = 1`                                      (5.3.11)
and
`A_{n-2}(a) A(aq) - A_{n-3}(aq) A(a) = (-a)^{n-1} q^{n(n-1)/2} A(aq^n)`. (5.3.12)

Encoding.
* (5.3.11) is a polynomial identity in `a` for `q` a primitive `n`th root of
  unity (`n ≥ 1`); stated over `ℂ` for all `a`.  Its proof is Theorem 5.2.1
  (relative decompositions mod `m`); left as `sorry`.
* (5.3.12): `A(b)` is `limUnder atTop (fun N => A_N(b))`; the definition
  `A(a) := lim A_n(a)` presupposes that the limit exists, so the theorem
  assumes the limits exist at the points `a q^k`, `0 ≤ k ≤ n`, that occur in
  the book's proof.  It is proved (for every `q`, by the book's iteration of
  (5.3.13)); the primitive-root hypothesis is then not needed.

Numerical check (mpmath, 40 digits).  (5.3.11): `n ∈ {3,4,5,7,10}`,
`q = e^{2πih/n}`, three values of `a`: residuals `< 1e-40`.  TRUE.
(5.3.12): **doubt** — at primitive roots of unity the sequence `A_N(a)` does
*not* converge for generic `a` (e.g. `n = 5, a = 0.1+0.1i`:
`|A_N - A_{N-1}| ≈ 0.112` for `N = 50,…,400`), so the literal `A(a)` does not
exist there and the literal (5.3.12) with truncated `A_{400}` in place of the
limit has residual `≈ 0.1`.  The book's derivation of (5.3.12) only uses the
recurrence (5.3.13) and is valid whenever the limits exist (e.g. `|q| < 1`).
The convergence hypothesis below may therefore be satisfiable only in
degenerate cases (e.g. `a = 0`) when `q` is a root of unity; see the report.
-/

namespace RNotes.PartI.Chapter05.Entry_5_3_3

open Filter Topology RNotes.PartI.Chapter05.Entry_5_3_1

section

open RNotesQseries

private lemma eq11_poch_ne_zero {q : ℂ} {n : ℕ} (hq : IsPrimitiveRoot q n)
    (k : ℕ) (hk : k < n) : qPochhammer q k ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qPochhammer_succ]
    exact mul_ne_zero (ih (by omega))
      (sub_ne_zero.mpr (Ne.symm
        (hq.pow_ne_one_of_pos_of_lt (show k + 1 ≠ 0 by omega) hk)))

/-- Cancellation of two successive Gaussian coefficients when their
    upper and lower indices sum to the primitive-root order. -/
private lemma eq11_binom_cancel {q : ℂ} {n j m : ℕ}
    (hq : IsPrimitiveRoot q n) (hj : 0 < j) (hjm : j ≤ m)
    (hsum : j + m = n) :
    q ^ j * gaussianBinom q m j + gaussianBinom q (m - 1) (j - 1) = 0 := by
  have hm : 0 < m := by omega
  have hjn : j < n := by omega
  have h1 := PartI.Ch03.gaussianBinom_mul_qPochhammer_eq q m j hjm
  have h2 := PartI.Ch03.gaussianBinom_mul_qPochhammer_eq q (m - 1) (j - 1)
    (by omega : j - 1 ≤ m - 1)
  have he : m - 1 - (j - 1) = m - j := by omega
  rw [he] at h2
  have hpj := PartI.Ch03.qPochhammer_eq_pred_mul q (n := j) hj
  have hpm := PartI.Ch03.qPochhammer_eq_pred_mul q (n := m) hm
  have hd : (1 - q ^ j) * qPochhammer q (j - 1) * qPochhammer q (m - j) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr (Ne.symm
        (hq.pow_ne_one_of_pos_of_lt (show j ≠ 0 by omega) hjn)))
        (eq11_poch_ne_zero hq (j - 1) (by omega)))
      (eq11_poch_ne_zero hq (m - j) (by omega))
  have hp : q ^ j * q ^ m = 1 := by
    rw [← pow_add, hsum, hq.pow_eq_one]
  have hz :
      (q ^ j * gaussianBinom q m j + gaussianBinom q (m - 1) (j - 1)) *
        ((1 - q ^ j) * qPochhammer q (j - 1) * qPochhammer q (m - j)) = 0 := by
    calc
      _ = q ^ j * (gaussianBinom q m j * qPochhammer q j * qPochhammer q (m - j)) +
          (1 - q ^ j) *
            (gaussianBinom q (m - 1) (j - 1) * qPochhammer q (j - 1) *
              qPochhammer q (m - j)) := by
        rw [hpj]
        ring
      _ = (1 - q ^ j * q ^ m) * qPochhammer q (m - 1) := by
        rw [h1, h2, hpm]
        ring
      _ = 0 := by rw [hp, sub_self, zero_mul]
  exact (mul_eq_zero.mp hz).resolve_right hd

private lemma eq11_Aint_nat (q a : ℂ) (m : ℕ) : Aint q a (m : ℤ) = A q a m := by
  unfold Aint
  have h1 : (m : ℤ) ≠ -1 := by omega
  have h2 : ¬ ((m : ℤ) < 0) := by omega
  rw [if_neg h1, if_neg h2]
  simp

/-- Entry 5.3.3, (5.3.11). -/
theorem entry_5_3_3_eq11 (n : ℕ) (hn : 0 < n) (q a : ℂ) (hq : IsPrimitiveRoot q n) :
    Aint q a ((n : ℤ) - 1) + a * Aint q (a * q) ((n : ℤ) - 3) = 1 := by
  rcases n with _ | _ | _ | m
  · omega
  · norm_num [Aint, A, Finset.sum_range_succ]
  · have hq1 : q ≠ 1 := hq.ne_one (by decide)
    have hq2 : q ^ 2 = 1 := hq.pow_eq_one
    have hf : (q - 1) * (q + 1) = 0 := by
      linear_combination hq2
    have hh : q + 1 = 0 := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hq1)
    have hneg : q = -1 := by linear_combination hh
    rw [hneg]
    norm_num [Aint, A, Finset.sum_range_succ, gaussianBinom] <;> ring
  · change Aint q a (((m + 3 : ℕ) : ℤ) - 1) +
      a * Aint q (a * q) (((m + 3 : ℕ) : ℤ) - 3) = 1
    have e1 : (((m + 3 : ℕ) : ℤ) - 1) = ((m + 2 : ℕ) : ℤ) := by omega
    have e2 : (((m + 3 : ℕ) : ℤ) - 3) = (m : ℤ) := by omega
    rw [e1, e2, eq11_Aint_nat, eq11_Aint_nat]
    have hA : A q a (m + 2) =
        (∑ i ∈ Finset.range ((m + 3) / 2),
          a ^ (i + 1) * q ^ ((i + 1) ^ 2) *
            gaussianBinom q (m + 2 - (i + 1) + 1) (i + 1)) + 1 := by
      unfold A
      rw [show m + 2 + 1 = m + 3 by omega, Finset.sum_range_succ']
      simp
    have hB : a * A q (a * q) m =
        ∑ i ∈ Finset.range ((m + 3) / 2),
          a * ((a * q) ^ i * q ^ (i ^ 2) * gaussianBinom q (m - i + 1) i) := by
      unfold A
      rw [show (m + 1) / 2 + 1 = (m + 3) / 2 by omega, Finset.mul_sum]
    have hz : ∀ i ∈ Finset.range ((m + 3) / 2),
        a ^ (i + 1) * q ^ ((i + 1) ^ 2) *
            gaussianBinom q (m + 2 - (i + 1) + 1) (i + 1) +
          a * ((a * q) ^ i * q ^ (i ^ 2) * gaussianBinom q (m - i + 1) i) = 0 := by
      intro i hi
      simp only [Finset.mem_range] at hi
      have hj : 0 < i + 1 := by omega
      have hjm : i + 1 ≤ m + 3 - (i + 1) := by omega
      have hs : i + 1 + (m + 3 - (i + 1)) = m + 3 := by omega
      have hc := eq11_binom_cancel hq hj hjm hs
      have et : m + 2 - (i + 1) + 1 = m + 3 - (i + 1) := by omega
      have eb : m - i + 1 = m + 3 - (i + 1) - 1 := by omega
      have ei : i + 1 - 1 = i := by omega
      rw [ei] at hc
      rw [et, eb, show (i + 1)^2 = i^2 + i + (i + 1) by ring,
        pow_add q (i^2 + i) (i + 1), pow_add q (i^2) i,
        mul_pow, pow_succ a i]
      linear_combination (a ^ i * a * q ^ (i ^ 2) * q ^ i) * hc
    rw [hA, hB, add_right_comm, ← Finset.sum_add_distrib,
      Finset.sum_eq_zero hz, zero_add]

end

/-- `A(b) := lim_{N→∞} A_N(b)`. -/
noncomputable def Alim (q b : ℂ) : ℂ := limUnder atTop (fun N => A q b N)

private lemma Aint_nat (q a : ℂ) (m : ℕ) : Aint q a (m : ℤ) = A q a m := by
  unfold Aint
  have h1 : (m : ℤ) ≠ -1 := by omega
  have h2 : ¬ ((m : ℤ) < 0) := by omega
  rw [if_neg h1, if_neg h2]
  simp

private lemma A_rec (q b : ℂ) (N : ℕ) :
    A q b (N + 2) = A q (b * q) (N + 1) + b * q * A q (b * q ^ 2) N := by
  have h := entry_5_3_1_ii q b (N + 2)
  have e1 : ((N + 2 : ℕ) : ℤ) - 1 = ((N + 1 : ℕ) : ℤ) := by push_cast; ring
  have e2 : ((N + 2 : ℕ) : ℤ) - 2 = ((N : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, Aint_nat, Aint_nat, Aint_nat] at h
  exact h

private lemma lim_rec (q b : ℂ) (h0 : ∃ L, Tendsto (fun N => A q b N) atTop (𝓝 L))
    (h1 : ∃ L, Tendsto (fun N => A q (b * q) N) atTop (𝓝 L))
    (h2 : ∃ L, Tendsto (fun N => A q (b * q ^ 2) N) atTop (𝓝 L)) :
    Alim q b = Alim q (b * q) + b * q * Alim q (b * q ^ 2) := by
  obtain ⟨L0, hL0⟩ := h0
  obtain ⟨L1, hL1⟩ := h1
  obtain ⟨L2, hL2⟩ := h2
  rw [Alim, Alim, Alim, hL0.limUnder_eq, hL1.limUnder_eq, hL2.limUnder_eq]
  have hA : Tendsto (fun N => A q b (N + 2)) atTop (𝓝 L0) :=
    hL0.comp (tendsto_add_atTop_nat 2)
  have hB : Tendsto (fun N => A q (b * q) (N + 1) + b * q * A q (b * q ^ 2) N) atTop
      (𝓝 (L1 + b * q * L2)) :=
    (hL1.comp (tendsto_add_atTop_nat 1)).add (hL2.const_mul (b * q))
  simp only [← A_rec] at hB
  exact tendsto_nhds_unique hA hB

private lemma tri (j : ℕ) : (j + 1 + 1) * (j + 1) / 2 = (j + 1) * j / 2 + (j + 1) := by
  have : (j + 1 + 1) * (j + 1) = (j + 1) * j + 2 * (j + 1) := by ring
  rw [this, Nat.add_mul_div_left _ _ (by norm_num)]

private lemma general (q : ℂ) (j : ℕ) : ∀ b : ℂ,
    (∀ k ≤ j + 1, ∃ L, Tendsto (fun N => A q (b * q ^ k) N) atTop (𝓝 L)) →
    Aint q b ((j : ℤ) - 1) * Alim q (b * q) - Aint q (b * q) ((j : ℤ) - 2) * Alim q b =
      (-b) ^ j * q ^ ((j + 1) * j / 2) * Alim q (b * q ^ (j + 1)) := by
  induction j with
  | zero =>
    intro b _
    simp [Aint]
  | succ j ih =>
    intro b hconv
    have hconv' : ∀ k ≤ j + 1, ∃ L, Tendsto (fun N => A q (b * q * q ^ k) N) atTop (𝓝 L) := by
      intro k hk
      have := hconv (k + 1) (by omega)
      simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using this
    have IH := ih (b * q) hconv'
    have hb0 := hconv 0 (by omega)
    have hb1 := hconv 1 (by omega)
    have hb2 := hconv 2 (by omega)
    simp only [pow_zero, mul_one, pow_one] at hb0 hb1
    have hlim := lim_rec q b hb0 hb1 hb2
    have hrec := entry_5_3_1_ii q b j
    have e1 : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by push_cast; ring
    have e2 : ((j + 1 : ℕ) : ℤ) - 2 = (j : ℤ) - 1 := by push_cast; ring
    rw [e1, e2, hrec, hlim]
    have eq1 : b * q * q = b * q ^ 2 := by ring
    have eq2 : b * q * q ^ (j + 1) = b * q ^ (j + 1 + 1) := by ring
    rw [eq1, eq2] at IH
    rw [tri, pow_add (q), pow_succ (-b)]
    linear_combination (-(b * q)) * IH

/-- Entry 5.3.3, (5.3.12), with `A(b) := lim_{N→∞} A_N(b)` (limits assumed to exist,
as presupposed by the definition). -/
theorem entry_5_3_3_eq12 (n : ℕ) (hn : 0 < n) (q a : ℂ) (hq : IsPrimitiveRoot q n)
    (hconv : ∀ k ≤ n, ∃ L, Tendsto (fun N => A q (a * q ^ k) N) atTop (𝓝 L)) :
    Aint q a ((n : ℤ) - 2) * Alim q (a * q) - Aint q (a * q) ((n : ℤ) - 3) * Alim q a =
      (-a) ^ (n - 1) * q ^ (n * (n - 1) / 2) * Alim q (a * q ^ n) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h := general q j a hconv
  have e1 : ((j + 1 : ℕ) : ℤ) - 2 = (j : ℤ) - 1 := by push_cast; ring
  have e2 : ((j + 1 : ℕ) : ℤ) - 3 = (j : ℤ) - 2 := by push_cast; ring
  rw [e1, e2, h]
  simp

end RNotes.PartI.Chapter05.Entry_5_3_3


