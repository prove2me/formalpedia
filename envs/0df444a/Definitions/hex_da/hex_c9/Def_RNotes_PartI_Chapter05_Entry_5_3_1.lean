-- Prove2me | Definitions.hex_da.hex_c9.Def_RNotes_PartI_Chapter05_Entry_5_3_1
-- name    : RNotes_PartI_Chapter05_Entry_5_3_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:41:30.762496+00:00
-- url     : https://prove2.me/theorems/dac94672-38e7-5546-9693-080fce2a2b31
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.Entry_5_3_1
-- statement:
--   Support module `RNotes.PartI.Chapter05.Entry_5_3_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 28 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.Entry_5_3_1 of the rnote repository at 70aab5fc.

import Definitions.hex_78.hex_3c.Def_RNotesQseries_Chapter03

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 5.3.1 (Lost Notebook p. 57)

Source: Andrews–Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 134,
one-based PDF page 142.

Transcription (from the rendered page).  Gaussian coefficients (5.3.2):
`[k,0]_q = [k,k]_q = 1`, `[k,l]_q = (q)_k / ((q)_l (q)_{k-l})` for `0 < l < k`
(a polynomial in `q`).

*Entry 5.3.1.* Let `A_0 ≡ 1`, `A_{-1} ≡ 1`, and `A_{-2} ≡ 0`.  For `n ≥ 1`, let
`A_n(a) = ∑_{j=0}^{[(n+1)/2]} a^j q^{j^2} [n-j+1, j]_q`.  Then, for `n ≥ 0`,

* (i)   `A_{n-1}(a) A_{n-1}(aq) - A_n(a) A_{n-2}(aq) = (-a)^n q^{n(n+1)/2}`,
* (ii)  `A_n(a) = A_{n-1}(aq) + aq A_{n-2}(aq^2)`,
* (iii) `A_n(a) = A_{n-1}(a) + a q^n A_{n-2}(a)`,
* (iv)  `1/(1 + aq/(1 + aq^2/(1 + ⋯ + aq^n/(1+η)))) =
         (A_{n-1}(aq) + η A_{n-2}(aq)) / (A_n(a) + η A_{n-1}(a))`.

Encoding notes.
* The Gaussian coefficient is the q-series package's polynomial
  `RNotesQseries.gaussianBinom` (q-Pascal recursion), which is the
  polynomial `(q)_k/((q)_l(q)_{k-l})` of (5.3.2) (the book itself notes (5.3.2)
  is a polynomial in `q`).  The formula for `A_n` at `n = 0` gives `1`,
  consistent with `A_0 ≡ 1`.
* `Aint q a : ℤ → R` is `A_n(a)` with the conventions `A_{-1} = 1`, `A_{-2} = 0`
  (other negative indices never occur; they are set to `0`).
* (iv): the finite continued fraction is encoded by the recursion
  `cf 0 a = 1/(1+η)`, `cf (n+1) a = 1/(1 + a q · cf n (a q))`, which is the
  displayed fraction read from the outside in.  Since Lean's division is total,
  (iv) is stated under the hypothesis `cfDefined` that every partial
  denominator of the displayed continued fraction is nonzero (i.e. the left side
  is a genuine continued fraction value).  The conclusion also asserts that the
  right-hand denominator is then nonzero.

Numerical check: (i)–(iv) verified exactly with sympy as rational-function
identities for `n = 0, …, 7` (all residuals `0`).  Verdict: TRUE.
-/

namespace RNotes.PartI.Chapter05.Entry_5_3_1

open RNotesQseries

section Ring

variable {R : Type*} [CommRing R]

/-- `A_n(a) = ∑_{j=0}^{[(n+1)/2]} a^j q^{j^2} [n-j+1, j]_q` for `n ≥ 0`. -/
def A (q a : R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range ((n + 1) / 2 + 1), a ^ j * q ^ (j ^ 2) * gaussianBinom q (n - j + 1) j

/-- `A_n(a)` for integer `n ≥ -2` with `A_{-1} = 1`, `A_{-2} = 0`. -/
def Aint (q a : R) (n : ℤ) : R :=
  if n = -1 then 1 else if n < 0 then 0 else A q a n.toNat

/-- Full (unbounded) sum with top parameter `N = n + 1`. -/
private def S (q a : R) (N : ℕ) : R :=
  ∑ j ∈ Finset.range (N + 1), a ^ j * q ^ (j ^ 2) * gaussianBinom q (N - j) j

/-- `B k = A_{k-2}`. -/
private def B (q a : R) : ℕ → R
  | 0 => 0
  | k + 1 => S q a k

private lemma gb_zero_of_lt (q : R) {n k : ℕ} (h : n < k) : gaussianBinom q n k = 0 :=
  PartI.Ch03.gaussianBinom_eq_zero_of_lt q h

private lemma pascal_alt' (q : R) (n k : ℕ) :
    gaussianBinom q (n + 1) (k + 1) = q ^ (k + 1) * gaussianBinom q n (k + 1) +
      gaussianBinom q n k := by
  by_cases hk : k ≤ n
  · exact PartI.Ch03.gaussianBinom_pascal_alt q n k hk
  · rw [gb_zero_of_lt q (by omega : n + 1 < k + 1), gb_zero_of_lt q (by omega : n < k + 1),
      gb_zero_of_lt q (by omega : n < k)]
    ring

private lemma pascal (q : R) (n k : ℕ) :
    gaussianBinom q (n + 1) (k + 1) = gaussianBinom q n (k + 1) +
      q ^ (n - k) * gaussianBinom q n k := rfl

private lemma A_eq_S (q a : R) (n : ℕ) : A q a n = S q a (n + 1) := by
  unfold A S
  apply Finset.sum_subset_zero_on_sdiff
  · intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  · intro j hj
    simp only [Finset.mem_sdiff, Finset.mem_range] at hj
    rw [gb_zero_of_lt q (by omega)]
    ring
  · intro j hj
    simp only [Finset.mem_range] at hj
    have : n - j + 1 = n + 1 - j := by omega
    rw [this]

private lemma Aint_eq_B (q a : R) (k : ℕ) : Aint q a ((k : ℤ) - 2) = B q a k := by
  rcases k with _ | _ | k
  · simp [Aint, B]
  · simp [Aint, B, S]
  · simp only [B]
    rw [← A_eq_S]
    unfold Aint
    have h1 : ((k + 1 + 1 : ℕ) : ℤ) - 2 ≠ -1 := by omega
    have h2 : ¬ (((k + 1 + 1 : ℕ) : ℤ) - 2 < 0) := by omega
    have h3 : (((k + 1 + 1 : ℕ) : ℤ) - 2).toNat = k := by omega
    rw [if_neg h1, if_neg h2, h3]

private lemma Aint_n (q a : R) (n : ℕ) : Aint q a (n : ℤ) = B q a (n + 2) := by
  rw [← Aint_eq_B]; congr 1; push_cast; ring

private lemma Aint_n1 (q a : R) (n : ℕ) : Aint q a ((n : ℤ) - 1) = B q a (n + 1) := by
  rw [← Aint_eq_B]; congr 1; push_cast; ring

private lemma Aint_n2 (q a : R) (n : ℕ) : Aint q a ((n : ℤ) - 2) = B q a n :=
  Aint_eq_B q a n

private lemma S_zero (q a : R) : S q a 0 = 1 := by simp [S]

private lemma S_one (q a : R) : S q a 1 = 1 := by
  simp [S, Finset.sum_range_succ]

/-- Recurrence (iii) for the full sums. -/
private lemma S_rec_iii (q a : R) (N : ℕ) :
    S q a (N + 2) = S q a (N + 1) + a * q ^ (N + 1) * S q a N := by
  unfold S
  rw [Finset.sum_range_succ' _ (N + 2), Finset.sum_range_succ _ (N + 1),
    Finset.sum_range_succ' _ (N + 1)]
  have hlast : a ^ (N + 1 + 1) * q ^ ((N + 1 + 1) ^ 2) *
      gaussianBinom q (N + 2 - (N + 1 + 1)) (N + 1 + 1) = 0 := by
    rw [gb_zero_of_lt q (by omega)]; ring
  rw [hlast, Finset.mul_sum]
  have key : ∀ i ∈ Finset.range (N + 1),
      a ^ (i + 1) * q ^ ((i + 1) ^ 2) * gaussianBinom q (N + 2 - (i + 1)) (i + 1) =
        a ^ (i + 1) * q ^ ((i + 1) ^ 2) * gaussianBinom q (N + 1 - (i + 1)) (i + 1) +
          a * q ^ (N + 1) * (a ^ i * q ^ (i ^ 2) * gaussianBinom q (N - i) i) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    have e1 : N + 2 - (i + 1) = (N - i) + 1 := by omega
    have e2 : N + 1 - (i + 1) = N - i := by omega
    rw [e1, e2, pascal]
    by_cases h : i + i ≤ N
    · have e3 : N - i - i + i ^ 2 + 2 * i + 1 = N + 1 + i ^ 2 := by omega
      have : q ^ ((i + 1) ^ 2) * q ^ (N - i - i) = q ^ (N + 1) * q ^ (i ^ 2) := by
        rw [← pow_add, ← pow_add]; congr 1; ring_nf; omega
      linear_combination (a ^ (i + 1) * gaussianBinom q (N - i) i) * this
    · rw [gb_zero_of_lt q (by omega : N - i < i)]
      ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib]
  simp
  ring

/-- Recurrence (ii) for the full sums. -/
private lemma S_rec_ii (q a : R) (N : ℕ) :
    S q a (N + 2) = S q (a * q) (N + 1) + a * q * S q (a * q ^ 2) N := by
  unfold S
  rw [Finset.sum_range_succ' _ (N + 2), Finset.sum_range_succ _ (N + 1),
    Finset.sum_range_succ' _ (N + 1)]
  have hlast : a ^ (N + 1 + 1) * q ^ ((N + 1 + 1) ^ 2) *
      gaussianBinom q (N + 2 - (N + 1 + 1)) (N + 1 + 1) = 0 := by
    rw [gb_zero_of_lt q (by omega)]; ring
  rw [hlast, Finset.mul_sum]
  have key : ∀ i ∈ Finset.range (N + 1),
      a ^ (i + 1) * q ^ ((i + 1) ^ 2) * gaussianBinom q (N + 2 - (i + 1)) (i + 1) =
        (a * q) ^ (i + 1) * q ^ ((i + 1) ^ 2) * gaussianBinom q (N + 1 - (i + 1)) (i + 1) +
          a * q * ((a * q ^ 2) ^ i * q ^ (i ^ 2) * gaussianBinom q (N - i) i) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    have e1 : N + 2 - (i + 1) = (N - i) + 1 := by omega
    have e2 : N + 1 - (i + 1) = N - i := by omega
    rw [e1, e2, pascal_alt']
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib]
  simp
  ring

private lemma B_rec_iii (q a : R) (k : ℕ) :
    B q a (k + 2) = B q a (k + 1) + a * q ^ k * B q a k := by
  rcases k with _ | k
  · simp [B, S_zero, S_one]
  · simp only [B]
    rw [S_rec_iii]

private lemma B_rec_ii (q a : R) (k : ℕ) :
    B q a (k + 2) = B q (a * q) (k + 1) + a * q * B q (a * q ^ 2) k := by
  rcases k with _ | k
  · simp [B, S_zero, S_one]
  · simp only [B]
    rw [S_rec_ii]

private lemma tri (n : ℕ) : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
  have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [this, Nat.add_mul_div_left _ _ (by norm_num)]

private lemma B_det (q a : R) (n : ℕ) :
    B q a (n + 1) * B q (a * q) (n + 1) - B q a (n + 2) * B q (a * q) n =
      (-a) ^ n * q ^ (n * (n + 1) / 2) := by
  induction n with
  | zero => simp [B, S_zero]
  | succ n ih =>
    have h1 := B_rec_iii q (a * q) n
    have h2 := B_rec_iii q a (n + 1)
    rw [show n + 1 + 2 = n + 3 by ring] at h2
    rw [show n + 1 + 1 = n + 2 by ring, h2, h1, tri, pow_add, pow_succ]
    linear_combination (-(a * q ^ (n + 1))) * ih

/-- Entry 5.3.1 (i). -/
theorem entry_5_3_1_i (q a : R) (n : ℕ) :
    Aint q a ((n : ℤ) - 1) * Aint q (a * q) ((n : ℤ) - 1) -
        Aint q a (n : ℤ) * Aint q (a * q) ((n : ℤ) - 2) =
      (-a) ^ n * q ^ (n * (n + 1) / 2) := by
  simp only [Aint_n, Aint_n1, Aint_n2]
  exact B_det q a n

/-- Entry 5.3.1 (ii). -/
theorem entry_5_3_1_ii (q a : R) (n : ℕ) :
    Aint q a (n : ℤ) = Aint q (a * q) ((n : ℤ) - 1) + a * q * Aint q (a * q ^ 2) ((n : ℤ) - 2) := by
  simp only [Aint_n, Aint_n1, Aint_n2]
  exact B_rec_ii q a n

/-- Entry 5.3.1 (iii). -/
theorem entry_5_3_1_iii (q a : R) (n : ℕ) :
    Aint q a (n : ℤ) = Aint q a ((n : ℤ) - 1) + a * q ^ n * Aint q a ((n : ℤ) - 2) := by
  simp only [Aint_n, Aint_n1, Aint_n2]
  exact B_rec_iii q a n

end Ring

section Field

variable {K : Type*} [Field K]

/-- The finite continued fraction
`1/(1 + aq/(1 + aq^2/(1 + ⋯ + aq^n/(1+η))))`, read from the outside in. -/
def cf (q η : K) : ℕ → K → K
  | 0, _ => 1 / (1 + η)
  | n + 1, a => 1 / (1 + a * q * cf q η n (a * q))

/-- Every partial denominator of the continued fraction `cf q η n a` is nonzero. -/
def cfDefined (q η : K) : ℕ → K → Prop
  | 0, _ => 1 + η ≠ 0
  | n + 1, a => cfDefined q η n (a * q) ∧ 1 + a * q * cf q η n (a * q) ≠ 0

private lemma cf_aux (q η : K) (n : ℕ) :
    ∀ a : K, cfDefined q η n a →
      B q a (n + 2) + η * B q a (n + 1) ≠ 0 ∧
        cf q η n a * (B q a (n + 2) + η * B q a (n + 1)) =
          B q (a * q) (n + 1) + η * B q (a * q) n := by
  induction n with
  | zero =>
    intro a h
    simp only [cfDefined] at h
    simp only [B, S_zero, S_one, cf]
    simp only [mul_zero, add_zero, mul_one]
    refine ⟨by simpa [add_comm] using h, ?_⟩
    field_simp
  | succ n ih =>
    intro a h
    obtain ⟨hd, hne⟩ := h
    obtain ⟨hD, hcf⟩ := ih (a * q) hd
    have hrec1 : B q a (n + 1 + 2) = B q (a * q) (n + 2) + a * q * B q (a * q * q) (n + 1) := by
      rw [B_rec_ii]; ring_nf
    have hrec2 : B q a (n + 1 + 1) = B q (a * q) (n + 1) + a * q * B q (a * q * q) n := by
      rw [B_rec_ii]; ring_nf
    have hsum : B q a (n + 1 + 2) + η * B q a (n + 1 + 1) =
        (B q (a * q) (n + 2) + η * B q (a * q) (n + 1)) * (1 + a * q * cf q η n (a * q)) := by
      rw [hrec1, hrec2]
      linear_combination (-(a * q)) * hcf
    refine ⟨by rw [hsum]; exact mul_ne_zero hD hne, ?_⟩
    rw [hsum]
    simp only [cf]
    field_simp

/-- Entry 5.3.1 (iv). -/
theorem entry_5_3_1_iv (q η a : K) (n : ℕ) (h : cfDefined q η n a) :
    Aint q a (n : ℤ) + η * Aint q a ((n : ℤ) - 1) ≠ 0 ∧
      cf q η n a =
        (Aint q (a * q) ((n : ℤ) - 1) + η * Aint q (a * q) ((n : ℤ) - 2)) /
          (Aint q a (n : ℤ) + η * Aint q a ((n : ℤ) - 1)) := by
  simp only [Aint_n, Aint_n1, Aint_n2]
  obtain ⟨hD, hcf⟩ := cf_aux q η n a h
  refine ⟨hD, ?_⟩
  rw [eq_div_iff hD, hcf]

/-- Canonical name for the printed entry (master audit 2026-10-04: checked against the
rendered printed page; same statement as the theorem it re-exports). -/
theorem entry_5_3_1 (q η a : K) (n : ℕ) (h : cfDefined q η n a) :
    (Aint q a ((n : ℤ) - 1) * Aint q (a * q) ((n : ℤ) - 1) -
        Aint q a (n : ℤ) * Aint q (a * q) ((n : ℤ) - 2) =
      (-a) ^ n * q ^ (n * (n + 1) / 2)) ∧
    (Aint q a (n : ℤ) =
      Aint q (a * q) ((n : ℤ) - 1) + a * q * Aint q (a * q ^ 2) ((n : ℤ) - 2)) ∧
    (Aint q a (n : ℤ) = Aint q a ((n : ℤ) - 1) + a * q ^ n * Aint q a ((n : ℤ) - 2)) ∧
    (Aint q a (n : ℤ) + η * Aint q a ((n : ℤ) - 1) ≠ 0 ∧
      cf q η n a =
        (Aint q (a * q) ((n : ℤ) - 1) + η * Aint q (a * q) ((n : ℤ) - 2)) /
          (Aint q a (n : ℤ) + η * Aint q a ((n : ℤ) - 1))) :=
  ⟨entry_5_3_1_i q a n, entry_5_3_1_ii q a n, entry_5_3_1_iii q a n,
    entry_5_3_1_iv q η a n h⟩

end Field

end RNotes.PartI.Chapter05.Entry_5_3_1


