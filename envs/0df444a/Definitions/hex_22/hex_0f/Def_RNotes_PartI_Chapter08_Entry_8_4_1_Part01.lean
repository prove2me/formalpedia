-- Prove2me | Definitions.hex_22.hex_0f.Def_RNotes_PartI_Chapter08_Entry_8_4_1_Part01
-- name    : RNotes_PartI_Chapter08_Entry_8_4_1_Part01
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:22:55.739899+00:00
-- url     : https://prove2.me/theorems/220f34f0-cc04-549e-82ab-7566c40c39f6
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_4_1_Part01
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_4_1_Part01` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 38 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_4_1_Part01 of the rnote repository at 10f18208.

import Definitions.hex_34.hex_43.Def_RNotes_PartI_Chapter08_Entry_8_4_1_TailEquiv
import Definitions.hex_1c.hex_4b.Def_RNotes_PartI_Chapter08_Entry_8_2_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 8.4.1 part 01: infrastructure

Route of chatgpt-answers/Q8429-96fa3dfe.md: the even-depth approximants of (8.4.2) are a Möbius image of the
Entry 8.2.2 approximants at the inverted base `q⁻¹` and parameter `a = 0`:

    1 / firstTail q (2n+2) 1 = -omega^2 - omega / approximant q⁻¹ 0 (n+2)

(checked with mpmath at 40 digits, 60 cases, max error 2e-40), valid under local nonvanishing of the chain.
Coordinator sprint, 2026-09-28.
-/

namespace RNotes.PartI.Chapter08.Entry_8_4_1_Part01

open RNotes.PartI.Chapter08.Entry_8_4_1 RNotes.PartI.Chapter08.Entry_8_4_1_Omega
open RNotes.PartI.Chapter08.Entry_8_4_1_TailEquiv
open Filter Topology

lemma zpow_neg_nat_eq_inv_pow (q : ℂ) (k : ℕ) :
    q ^ (-(k : ℤ)) = (q⁻¹) ^ k := by
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- `secondTail` is literally the Entry 8.2.2 tail at the inverted base with `a = 0`. -/
lemma secondTail_eq_inverted_tail (q : ℂ) :
    ∀ n k : ℕ, secondTail q n k = RNotes.PartI.Chapter08.Entry_8_2_2.tail q⁻¹ 0 n k := by
  intro n
  induction n with
  | zero =>
      intro k
      rw [secondTail, RNotes.PartI.Chapter08.Entry_8_2_2.tail, zpow_neg_nat_eq_inv_pow]
      simp
  | succ n ih =>
      intro k
      rw [secondTail, RNotes.PartI.Chapter08.Entry_8_2_2.tail, ih (k + 1), zpow_neg_nat_eq_inv_pow]

lemma inverted_approximant_eq_secondTail (q : ℂ) (n : ℕ) :
    RNotes.PartI.Chapter08.Entry_8_2_2.approximant q⁻¹ 0 (n + 2) =
      1 / (1 - 1 / secondTail q n 1) := by
  unfold RNotes.PartI.Chapter08.Entry_8_2_2.approximant
  rw [show n + 2 - 2 = n by omega, ← secondTail_eq_inverted_tail q n 1]

lemma secondTail_mobius (S : ℂ) :
    1 + omega / S = -omega ^ 2 - omega / (1 / (1 - 1 / S)) := by
  simp only [div_eq_mul_inv, one_mul, inv_inv]
  linear_combination omega_squared_add_omega_add_one

/-- The exact finite even-depth link (F). -/
lemma first_even_eq_inverted_approximant (q : ℂ) (hq0 : q ≠ 0) (n : ℕ)
    (hS : ∀ j ≤ n, secondTail q j (n - j + 1) ≠ 0)
    (hF : ∀ j ≤ n, firstTail q (2 * j + 1) (2 * (n - j) + 2) ≠ 0 ∧
      firstTail q (2 * j + 2) (2 * (n - j) + 1) ≠ 0) :
    1 / firstTail q (2 * n + 2) 1 =
      -omega ^ 2 - omega / RNotes.PartI.Chapter08.Entry_8_2_2.approximant q⁻¹ 0 (n + 2) := by
  have hc := tail_equiv_local q hq0 n 0 (by simpa using hS) (by simpa using hF)
  rw [inverted_approximant_eq_secondTail, ← secondTail_mobius]
  simpa using hc.symm

/-! ## Continuants of the base fraction (Q8429 §3) -/

/-- Forward continuant built by first-element expansion: `cont b n k` is the continuant of `b k, …, b (k+n-2)`
(`cont b 0 k = 0`, `cont b 1 k = 1`). -/
noncomputable def cont (b : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, k => b k * cont b (n + 1) (k + 1) - cont b n (k + 2)

lemma cont_last (b : ℕ → ℂ) :
    ∀ n k, cont b (n + 2) k = b (k + n) * cont b (n + 1) k - cont b n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    match n, ih with
    | 0, _ => simp [cont]
    | 1, _ => simp [cont]; ring
    | m + 2, ih =>
      have h1 := ih (m + 1) (by omega) (k + 1)
      have h2 := ih m (by omega) (k + 2)
      have e0 : cont b (m + 2 + 2) k = b k * cont b (m + 3) (k + 1) - cont b (m + 2) (k + 2) := rfl
      have e1 : cont b (m + 1 + 2) k = b k * cont b (m + 2) (k + 1) - cont b (m + 1) (k + 2) := rfl
      have e2 : cont b (m + 2) k = b k * cont b (m + 1) (k + 1) - cont b m (k + 2) := rfl
      have e3 : cont b (m + 3) (k + 1) = cont b (m + 1 + 2) (k + 1) := rfl
      rw [e0, show m + 2 + 1 = m + 1 + 2 by rfl, e1, e2, e3, h1, h2]
      rw [show k + 1 + (m + 1) = k + (m + 2) by ring, show k + 2 + m = k + (m + 2) by ring]
      ring

/-- Backward tails as continuant ratios. -/
lemma tail_eq_cont (b : ℕ → ℂ) (T : ℕ → ℕ → ℂ)
    (hT0 : ∀ k, T 0 k = b k) (hTs : ∀ n k, T (n + 1) k = b k - 1 / T n (k + 1)) :
    ∀ n k, (∀ j < n, cont b (j + 2) (k + n - j) ≠ 0) →
      T n k = cont b (n + 2) k / cont b (n + 1) (k + 1) := by
  intro n
  induction n with
  | zero => intro k _; simp [hT0, cont]
  | succ n ih =>
    intro k h
    have hne : cont b (n + 2) (k + 1) ≠ 0 := by
      have := h n (by omega); rwa [show k + (n + 1) - n = k + 1 by omega] at this
    have hrec := ih (k + 1) (by
      intro j hj; have := h j (by omega); rwa [show k + (n + 1) - j = k + 1 + n - j by omega] at this)
    have e : cont b (n + 1 + 2) k = b k * cont b (n + 2) (k + 1) - cont b (n + 1) (k + 1 + 1) := rfl
    rw [hTs, hrec, one_div, inv_div, e]
    field_simp

/-- `tri m = m(m+1)/2`, recursively. -/
def tri : ℕ → ℕ
  | 0 => 0
  | m + 1 => tri m + m + 1

/-- Numerator continuants of (8.1.1): `A₀ = 1`, `A₁ = 1 + q`, `A_m = (1+q^m) A_{m-1} - q^(2m-1) A_{m-2}`. -/
noncomputable def contA (q : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1 + q
  | m + 2 => (1 + q ^ (m + 2)) * contA q (m + 1) - q ^ (2 * m + 3) * contA q m

/-- Denominator continuants: same recurrence, `B₀ = B₁ = 1`. -/
noncomputable def contB (q : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1
  | m + 2 => (1 + q ^ (m + 2)) * contB q (m + 1) - q ^ (2 * m + 3) * contB q m

/-- The partial denominators of the inverted-base fraction. -/
noncomputable def binv (q : ℂ) (k : ℕ) : ℂ := 1 + (q⁻¹) ^ k

lemma scaled_step (q : ℂ) (hq0 : q ≠ 0) (X : ℕ → ℂ) (m : ℕ)
    (hX : X (m + 2) = binv q (m + 2) * X (m + 1) - X m) :
    q ^ tri (m + 2) * X (m + 2) =
      (1 + q ^ (m + 2)) * (q ^ tri (m + 1) * X (m + 1)) - q ^ (2 * m + 3) * (q ^ tri m * X m) := by
  have hinv : q ^ (m + 2) * (q⁻¹) ^ (m + 2) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
  have t1 : tri (m + 2) = tri (m + 1) + (m + 2) := by simp [tri]; ring
  have t2 : tri (m + 2) = tri m + (2 * m + 3) := by simp [tri]; ring
  rw [hX, mul_sub, t2, pow_add]
  have : q ^ tri m * q ^ (2 * m + 3) * (binv q (m + 2) * X (m + 1)) =
      (1 + q ^ (m + 2)) * (q ^ tri (m + 1) * X (m + 1)) := by
    have t3 : q ^ tri m * q ^ (2 * m + 3) = q ^ tri (m + 1) * q ^ (m + 2) := by
      rw [← pow_add, ← pow_add, ← t2, t1]
    rw [t3, binv]
    linear_combination (q ^ tri (m + 1) * X (m + 1)) * hinv
  rw [this]; ring

lemma contA_eq (q : ℂ) (hq0 : q ≠ 0) :
    ∀ m, contA q m = q ^ tri m * cont (binv q) (m + 1) 1 := by
  have key : ∀ m, contA q m = q ^ tri m * cont (binv q) (m + 1) 1 ∧
      contA q (m + 1) = q ^ tri (m + 1) * cont (binv q) (m + 2) 1 := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp [contA, tri, cont], ?_⟩
      simp [contA, tri, cont, binv]; field_simp; ring
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hl := cont_last (binv q) (m + 1) 1
      rw [show 1 + (m + 1) = m + 2 by ring] at hl
      have := scaled_step q hq0 (fun m => cont (binv q) (m + 1) 1) m hl
      try simp only at this
      rw [show m + 1 + 1 = m + 2 by rfl, show m + 1 + 2 = m + 3 by rfl, this]
      rw [show contA q (m + 2) = (1 + q ^ (m + 2)) * contA q (m + 1) - q ^ (2 * m + 3) * contA q m from rfl,
        ih.1, ih.2]
  exact fun m => (key m).1

lemma contB_eq (q : ℂ) (hq0 : q ≠ 0) :
    ∀ m, contB q m = q ^ tri m * (cont (binv q) (m + 1) 1 - cont (binv q) m 2) := by
  have key : ∀ m, contB q m = q ^ tri m * (cont (binv q) (m + 1) 1 - cont (binv q) m 2) ∧
      contB q (m + 1) = q ^ tri (m + 1) * (cont (binv q) (m + 2) 1 - cont (binv q) (m + 1) 2) := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp [contB, tri, cont], ?_⟩
      simp [contB, tri, cont, binv]; field_simp
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hl1 := cont_last (binv q) (m + 1) 1
      have hl2 := cont_last (binv q) m 2
      rw [show 1 + (m + 1) = m + 2 by ring] at hl1
      rw [show 2 + m = m + 2 by ring] at hl2
      have hE : (fun m => cont (binv q) (m + 1) 1 - cont (binv q) m 2) (m + 2) =
          binv q (m + 2) * (fun m => cont (binv q) (m + 1) 1 - cont (binv q) m 2) (m + 1) -
            (fun m => cont (binv q) (m + 1) 1 - cont (binv q) m 2) m := by
        (try simp only); rw [show m + 2 + 1 = m + 1 + 2 by rfl, hl1, hl2]; ring
      have := scaled_step q hq0 (fun m => cont (binv q) (m + 1) 1 - cont (binv q) m 2) m hE
      try simp only at this
      rw [show m + 1 + 1 = m + 2 by rfl, show m + 1 + 2 = m + 3 by rfl]
      rw [show m + 2 + 1 = m + 3 by rfl] at this
      rw [this, show contB q (m + 2) = (1 + q ^ (m + 2)) * contB q (m + 1) - q ^ (2 * m + 3) * contB q m from rfl,
        ih.1, ih.2]
  exact fun m => (key m).1

lemma invTail_eq_cont (q : ℂ) :
    ∀ n k, (∀ j < n, cont (binv q) (j + 2) (k + n - j) ≠ 0) →
      RNotes.PartI.Chapter08.Entry_8_2_2.tail q⁻¹ 0 n k =
        cont (binv q) (n + 2) k / cont (binv q) (n + 1) (k + 1) :=
  tail_eq_cont (binv q) (RNotes.PartI.Chapter08.Entry_8_2_2.tail q⁻¹ 0)
    (fun k => by simp [RNotes.PartI.Chapter08.Entry_8_2_2.tail, binv])
    (fun n k => by simp [RNotes.PartI.Chapter08.Entry_8_2_2.tail, binv])

/-- The Entry 8.2.2 approximant at base `q⁻¹`, `a = 0`, is the continuant ratio `A_{m+1} / B_{m+1}`. -/
lemma inverted_approximant_eq_contA_div_contB (q : ℂ) (hq0 : q ≠ 0) (m : ℕ)
    (hchain : ∀ j < m, cont (binv q) (j + 2) (1 + m - j) ≠ 0)
    (htop : cont (binv q) (m + 2) 1 ≠ 0) :
    RNotes.PartI.Chapter08.Entry_8_2_2.approximant q⁻¹ 0 (m + 2) = contA q (m + 1) / contB q (m + 1) := by
  unfold RNotes.PartI.Chapter08.Entry_8_2_2.approximant
  rw [show m + 2 - 2 = m by omega, invTail_eq_cont q m 1 hchain, contA_eq q hq0, contB_eq q hq0,
    mul_div_mul_left _ _ (pow_ne_zero _ hq0)]
  rw [show m + 1 + 1 = m + 2 by rfl, show 1 + 1 = 2 by rfl]
  rw [one_div (cont (binv q) (m + 2) 1 / _), inv_div]
  field_simp

/-! ## Continuants of (8.4.2) and the parity contraction (Q8429 §6) -/

/-- Partial numerators of (8.4.2): `firstTail q (n+1) k = 1 + alpha q k / firstTail q n (k+1)`. -/
noncomputable def alpha (q : ℂ) (k : ℕ) : ℂ := -((if Even k then omega ^ 2 else omega) * q ^ ((k + 1) / 2))

/-- Continuants of (8.4.2), first-element expansion (`contG q 0 k = 0`, `contG q 1 k = 1`). -/
noncomputable def contG (q : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, k => contG q (n + 1) (k + 1) + alpha q k * contG q n (k + 2)

lemma contG_last (q : ℂ) :
    ∀ n k, contG q (n + 3) k = contG q (n + 2) k + alpha q (k + n) * contG q (n + 1) k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    match n, ih with
    | 0, _ => simp [contG]
    | 1, _ => simp [contG]; ring
    | m + 2, ih =>
      have h1 := ih (m + 1) (by omega) (k + 1)
      have h2 := ih m (by omega) (k + 2)
      have e0 : contG q (m + 2 + 3) k = contG q (m + 4) (k + 1) + alpha q k * contG q (m + 3) (k + 2) := rfl
      have e1 : contG q (m + 2 + 2) k = contG q (m + 3) (k + 1) + alpha q k * contG q (m + 2) (k + 2) := rfl
      have e2 : contG q (m + 2 + 1) k = contG q (m + 2) (k + 1) + alpha q k * contG q (m + 1) (k + 2) := rfl
      rw [e0, e1, e2, show m + 4 = m + 1 + 3 by rfl, h1, show m + 3 = m + 0 + 3 by rfl, h2]
      rw [show k + 1 + (m + 1) = k + (m + 2) by ring, show k + 2 + m = k + (m + 2) by ring,
        show m + 1 + 2 = m + 3 by rfl, show m + 0 + 2 = m + 2 by rfl, show m + 0 + 1 = m + 1 by rfl]
      ring

lemma firstTail_succ_eq (q : ℂ) (n k : ℕ) :
    firstTail q (n + 1) k = 1 + alpha q k / firstTail q n (k + 1) := by
  rw [firstTail, alpha]; ring

lemma firstTail_eq_contG (q : ℂ) :
    ∀ n k, (∀ j < n, contG q (j + 2) (k + n - j) ≠ 0) →
      firstTail q n k = contG q (n + 2) k / contG q (n + 1) (k + 1) := by
  intro n
  induction n with
  | zero => intro k _; simp [firstTail, contG]
  | succ n ih =>
    intro k h
    have hne : contG q (n + 2) (k + 1) ≠ 0 := by
      have := h n (by omega); rwa [show k + (n + 1) - n = k + 1 by omega] at this
    have hrec := ih (k + 1) (by
      intro j hj; have := h j (by omega); rwa [show k + (n + 1) - j = k + 1 + n - j by omega] at this)
    have e : contG q (n + 1 + 2) k = contG q (n + 2) (k + 1) + alpha q k * contG q (n + 1) (k + 1 + 1) := rfl
    rw [firstTail_succ_eq, hrec, e]
    field_simp

lemma alpha_even (q : ℂ) (m : ℕ) : alpha q (2 * m + 2) = -(omega ^ 2 * q ^ (m + 1)) := by
  rw [alpha, if_pos ⟨m + 1, by ring⟩, show (2 * m + 2 + 1) / 2 = m + 1 by omega]

lemma alpha_odd (q : ℂ) (m : ℕ) : alpha q (2 * m + 3) = -(omega * q ^ (m + 2)) := by
  rw [alpha, if_neg (by rintro ⟨r, hr⟩; omega), show (2 * m + 3 + 1) / 2 = m + 2 by omega]

/-- Even/odd contraction: a sequence `g` obeying the (8.4.2) continuant recurrence is determined on both parities by a
solution `X` of the (8.1.1) recurrence. -/
lemma parity_contraction (q : ℂ) (g X : ℕ → ℂ)
    (hX : ∀ m, X (m + 2) = (1 + q ^ (m + 2)) * X (m + 1) - q ^ (2 * m + 3) * X m)
    (hgo : ∀ m, g (2 * m + 3) = g (2 * m + 2) + alpha q (2 * m + 2) * g (2 * m + 1))
    (hge : ∀ m, g (2 * m + 4) = g (2 * m + 3) + alpha q (2 * m + 3) * g (2 * m + 2))
    (h0 : g 1 = X 0) (h1 : g 2 = X 1 + omega ^ 2 * q * X 0) :
    ∀ m, g (2 * m + 1) = X m ∧ g (2 * m + 2) = X (m + 1) + omega ^ 2 * q ^ (m + 1) * X m := by
  intro m
  induction m with
  | zero => exact ⟨by simpa using h0, by simpa using h1⟩
  | succ m ih =>
    have ho : g (2 * (m + 1) + 1) = X (m + 1) := by
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, hgo, alpha_even, ih.1, ih.2]; ring
    refine ⟨ho, ?_⟩
    rw [show 2 * (m + 1) + 2 = 2 * m + 4 by ring, hge, alpha_odd, ← show 2 * (m + 1) + 1 = 2 * m + 3 by ring, ho,
      ih.2, hX m]
    have hw := omega_cubed
    linear_combination -(q ^ (m + 2) * X (m + 1)) * omega_squared_add_omega_add_one -
      (q ^ (m + 1) * q ^ (m + 2) * X m) * hw

/-- `U_m = -ω² A_m - ω B_m`, the numerators of the even convergents. -/
noncomputable def contU (q : ℂ) (m : ℕ) : ℂ := -omega ^ 2 * contA q m - omega * contB q m

lemma contA_rec (q : ℂ) (m : ℕ) :
    contA q (m + 2) = (1 + q ^ (m + 2)) * contA q (m + 1) - q ^ (2 * m + 3) * contA q m := rfl

lemma contU_rec (q : ℂ) (m : ℕ) :
    contU q (m + 2) = (1 + q ^ (m + 2)) * contU q (m + 1) - q ^ (2 * m + 3) * contU q m := by
  simp only [contU]
  rw [contA_rec, show contB q (m + 2) = (1 + q ^ (m + 2)) * contB q (m + 1) - q ^ (2 * m + 3) * contB q m from rfl]
  ring

lemma contG_one_parity (q : ℂ) :
    ∀ m, contG q (2 * m + 2) 1 = contA q m ∧
      contG q (2 * m + 3) 1 = contA q (m + 1) + omega ^ 2 * q ^ (m + 1) * contA q m := by
  have := parity_contraction q (fun n => contG q (n + 1) 1) (contA q) (contA_rec q)
    (fun m => by
      have h := contG_last q (2 * m + 1) 1
      (try simp only); rw [show 1 + (2 * m + 1) = 2 * m + 2 by ring] at h; exact h)
    (fun m => by
      have h := contG_last q (2 * m + 2) 1
      (try simp only); rw [show 1 + (2 * m + 2) = 2 * m + 3 by ring] at h; exact h)
    (by simp [contG, contA])
    (by
      simp only [contG, contA, alpha]
      simp
      linear_combination (-q) * omega_squared_add_omega_add_one)
  exact this

lemma contG_two_parity (q : ℂ) :
    ∀ m, contG q (2 * m + 1) 2 = contU q m ∧
      contG q (2 * m + 2) 2 = contU q (m + 1) + omega ^ 2 * q ^ (m + 1) * contU q m := by
  have := parity_contraction q (fun n => contG q n 2) (contU q) (contU_rec q)
    (fun m => by
      have h := contG_last q (2 * m) 2
      (try simp only); rw [show 2 + 2 * m = 2 * m + 2 by ring] at h; exact h)
    (fun m => by
      have h := contG_last q (2 * m + 1) 2
      (try simp only); rw [show 2 + (2 * m + 1) = 2 * m + 3 by ring] at h; exact h)
    (by simp [contG, contU, contA, contB]; linear_combination omega_squared_add_omega_add_one)
    (by
      simp [contG, contU, contA, contB]
      linear_combination (1 + omega ^ 2 * q) * omega_squared_add_omega_add_one)
  exact this

lemma inv_firstTail_eq_contG (q : ℂ) (N : ℕ) (h : ∀ j < N, contG q (j + 2) (1 + N - j) ≠ 0) :
    1 / firstTail q N 1 = contG q (N + 1) 2 / contG q (N + 2) 1 := by
  rw [firstTail_eq_contG q N 1 h, one_div, inv_div]

/-- Even convergents (Q8429 (6.5)): `1/firstTail q (2m) 1 = U_m / A_m`. -/
lemma inv_firstTail_even (q : ℂ) (m : ℕ) (h : ∀ j < 2 * m, contG q (j + 2) (1 + 2 * m - j) ≠ 0) :
    1 / firstTail q (2 * m) 1 = contU q m / contA q m := by
  rw [inv_firstTail_eq_contG q _ h, (contG_two_parity q m).1, (contG_one_parity q m).1]

/-- Odd convergents (Q8429 (6.6)). -/
lemma inv_firstTail_odd (q : ℂ) (m : ℕ) (h : ∀ j < 2 * m + 1, contG q (j + 2) (1 + (2 * m + 1) - j) ≠ 0) :
    1 / firstTail q (2 * m + 1) 1 =
      (contU q (m + 1) + omega ^ 2 * q ^ (m + 1) * contU q m) /
        (contA q (m + 1) + omega ^ 2 * q ^ (m + 1) * contA q m) := by
  rw [inv_firstTail_eq_contG q _ h, (contG_two_parity q m).2, (contG_one_parity q m).2]

/-! ## Assembly: part 01 from the product limits and eventual regularity (Q8429 §7) -/

lemma tendsto_of_even_odd {f : ℕ → ℂ} {L : ℂ}
    (he : Tendsto (fun m => f (2 * m)) atTop (𝓝 L)) (ho : Tendsto (fun m => f (2 * m + 1)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  rw [tendsto_atTop'] at he ho ⊢
  intro s hs
  obtain ⟨a, ha⟩ := he s hs
  obtain ⟨b, hb⟩ := ho s hs
  refine ⟨2 * a + 2 * b + 1, fun n hn => ?_⟩
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact ha m (by omega)
  · exact hb m (by omega)

lemma qPochInf_ne_zero (a q : ℂ) (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) : qPochInf a q ≠ 0 := by
  have := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one a q ha hq
  simpa [RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor, qPochInf] using this

/-- Entry 8.4.1 part 01 as a genuine limit, from the product limits (5.1)–(5.2) of the base continuants and eventual
nonvanishing of the (8.4.2) continuant chain. -/
theorem part01_tendsto_of_limits (q : ℂ) (hq : ‖q‖ < 1)
    (hA : Tendsto (contA q) atTop (𝓝 (1 / qPochInf q (q ^ 3))))
    (hB : Tendsto (contB q) atTop (𝓝 (1 / qPochInf (q ^ 2) (q ^ 3))))
    (hreg : ∀ᶠ N : ℕ in atTop, ∀ j < N, contG q (j + 2) (1 + N - j) ≠ 0) :
    Tendsto (fun n => 1 / firstTail q n 1) atTop
      (𝓝 (-omega ^ 2 - omega * qPochInf q (q ^ 3) / qPochInf (q ^ 2) (q ^ 3))) := by
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  set P1 := qPochInf q (q ^ 3) with hP1
  set P2 := qPochInf (q ^ 2) (q ^ 3) with hP2
  have h1 : P1 ≠ 0 := qPochInf_ne_zero q (q ^ 3) hq hq3
  have h2 : P2 ≠ 0 := qPochInf_ne_zero (q ^ 2) (q ^ 3) hq2 hq3
  have hAinf : (1 / P1) ≠ 0 := one_div_ne_zero h1
  have hU : Tendsto (contU q) atTop (𝓝 (-omega ^ 2 * (1 / P1) - omega * (1 / P2))) := by
    show Tendsto (fun m => contU q m) atTop _
    simp only [contU]
    exact (hA.const_mul (-omega ^ 2)).sub (hB.const_mul omega)
  have hlim : (-omega ^ 2 * (1 / P1) - omega * (1 / P2)) / (1 / P1) = -omega ^ 2 - omega * P1 / P2 := by
    field_simp
  rw [← hlim]
  have hpow : Tendsto (fun m : ℕ => q ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1)
  apply tendsto_of_even_odd
  · have heq : ∀ᶠ m : ℕ in atTop, 1 / firstTail q (2 * m) 1 = contU q m / contA q m := by
      have := hreg
      rw [eventually_atTop] at this ⊢
      obtain ⟨N0, hN0⟩ := this
      exact ⟨N0, fun m hm => inv_firstTail_even q m (hN0 (2 * m) (by omega))⟩
    exact (hU.div hA hAinf).congr' (heq.mono fun m hm => hm.symm)
  · have heq : ∀ᶠ m : ℕ in atTop, 1 / firstTail q (2 * m + 1) 1 =
        (contU q (m + 1) + omega ^ 2 * q ^ (m + 1) * contU q m) /
          (contA q (m + 1) + omega ^ 2 * q ^ (m + 1) * contA q m) := by
      have := hreg
      rw [eventually_atTop] at this ⊢
      obtain ⟨N0, hN0⟩ := this
      exact ⟨N0, fun m hm => inv_firstTail_odd q m (hN0 (2 * m + 1) (by omega))⟩
    have hU1 := hU.comp (tendsto_add_atTop_nat 1)
    have hA1 := hA.comp (tendsto_add_atTop_nat 1)
    have hnum := hU1.add ((hpow.const_mul (omega ^ 2)).mul hU)
    have hden := hA1.add ((hpow.const_mul (omega ^ 2)).mul hA)
    simp only [mul_zero, zero_mul, add_zero] at hnum hden
    exact (hnum.div hden hAinf).congr' (heq.mono fun m hm => hm.symm)

/-- The literal part 01 statement from the same inputs. -/
theorem part01_of_limits (q : ℂ) (hq : ‖q‖ < 1)
    (hA : Tendsto (contA q) atTop (𝓝 (1 / qPochInf q (q ^ 3))))
    (hB : Tendsto (contB q) atTop (𝓝 (1 / qPochInf (q ^ 2) (q ^ 3))))
    (hreg : ∀ᶠ N : ℕ in atTop, ∀ j < N, contG q (j + 2) (1 + N - j) ≠ 0) :
    part01LiteralStatement q := by
  intro _ _
  exact (part01_tendsto_of_limits q hq hA hB hreg).limUnder_eq

/-- Part 02 from the same analytic inputs as part 01, plus `V ≠ 1` and eventual regularity of the (8.4.3) chain. -/
theorem part02_of_limits (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hA : Tendsto (contA q) atTop (𝓝 (1 / qPochInf q (q ^ 3))))
    (hB : Tendsto (contB q) atTop (𝓝 (1 / qPochInf (q ^ 2) (q ^ 3))))
    (hreg : ∀ᶠ N : ℕ in atTop, ∀ j < N, contG q (j + 2) (1 + N - j) ≠ 0)
    (hV : -omega ^ 2 - omega * qPochInf q (q ^ 3) / qPochInf (q ^ 2) (q ^ 3) ≠ 1)
    (hchain : ∀ᶠ n : ℕ in atTop,
      (∀ j ≤ n, secondTail q j (n - j + 1) ≠ 0) ∧
      (∀ j ≤ n, firstTail q (2 * j + 1) (2 * (n - j) + 2) ≠ 0 ∧
                firstTail q (2 * j + 2) (2 * (n - j) + 1) ≠ 0)) :
    part02LiteralStatement q := by
  intro _ _ _
  exact part02_of_tendsto q hq0 _ (part01_tendsto_of_limits q hq hA hB hreg) hV hchain

end RNotes.PartI.Chapter08.Entry_8_4_1_Part01


