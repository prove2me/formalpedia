-- Prove2me | solution 1 for MonoidProdQ.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-28T16:38:46.289762+00:00
-- url     : https://prove2.me/submissions/94390b0a-10ff-4740-8329-f8295034650e

import Definitions.hex_5c.hex_61.Def_MonoidProdQ_IsAperiodic

open MonoidProdQ
/-
Outline (idempotent-power sandwich). Strategy:
  (i)   From `p*q*r = q`, iterate the sandwich: `p^k * q * r^k = q` for all `k`.
  (ii)  Aperiodicity of `p` gives `a ≥ 1` with `p^a = p^(a+1)`; then `p^a` is idempotent
        (a consequence of the stable-power propagation lemma `stable_pow`).
  (iii) Taking `k = a` in (i): `q = p^a * q * r^a`; since `p^a` is idempotent, it
        "absorbs on the left": `p^a * q = q` (lemma `abs_left`, the risky hole).
  (iv)  From `p^a * q = q` and `p^(a+1) = p^a`, one more absorption gives `p*q = q`:
        `p*q = p*(p^a*q) = (p*p^a)*q = p^(a+1)*q = p^a*q = q`.
  (v)   The other conjunct `q = q*r` is the mirror image with aperiodicity of `r`.
-/

variable {M : Type*} [Monoid M]

namespace P2MHole01_853d60cc
universe u_1
theorem solution {M : Type u_1} [inst : Monoid M] {p q r : M} (h : p * q * r = q) (k : ℕ) :
  p ^ k * q * r ^ k = q := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, mul_one]
  | succ k ih =>
    calc
      p ^ (k + 1) * q * r ^ (k + 1)
        = (p * p ^ k) * q * (r ^ k * r) := by rw [pow_succ', pow_succ]
      _ = p * (p ^ k * q * r ^ k) * r := by simp only [mul_assoc]
      _ = p * q * r := by rw [ih]
      _ = q := h
end P2MHole01_853d60cc

/-- (i) Iterating the sandwich: `p*q*r = q` implies `p^k * q * r^k = q` for every `k`.
    Induction on `k`; each step conjugates the equation by one `p` on the left and
    one `r` on the right. -/
lemma iter_pow {p q r : M} (h : p * q * r = q) (k : ℕ) : p ^ k * q * r ^ k = q := by
  (first | exact P2MHole01_853d60cc.solution h k | (apply P2MHole01_853d60cc.solution <;> assumption))

namespace P2MHole02_cb4c3cdd
universe u_1
theorem solution {M : Type u_1} [inst : Monoid M] {x : M} (a : ℕ) (ha : (1 : ℕ) ≤ a)
  (h : x ^ a = x ^ (a + (1 : ℕ))) (n : ℕ) : x ^ (a + n) = x ^ a := by
  induction n with
  | zero =>
    rw [Nat.add_zero]
  | succ n ih =>
    rw [Nat.add_succ, pow_succ, ih, ← pow_succ, h.symm]
end P2MHole02_cb4c3cdd

/-- (ii) Stable powers: if `x^a = x^(a+1)` with `a ≥ 1`, then `x^(a+n) = x^a`
    for every `n ≥ 0`. (Induction on `n`; the base is definitional.) -/
lemma stable_pow {x : M} (a : ℕ) (ha : 1 ≤ a) (h : x ^ a = x ^ (a + 1)) (n : ℕ) :
    x ^ (a + n) = x ^ a := by
  (first | exact P2MHole02_cb4c3cdd.solution a ha h n | (apply P2MHole02_cb4c3cdd.solution <;> assumption))

/-- (consequence) An aperiodic power is idempotent: `x^a = x^(a+1)` (`a ≥ 1`) implies
    `x^a * x^a = x^a` (it is `x^(2a) = x^(a+a)` and `2a ≥ a + 1`). -/
lemma idem_pow {x : M} (a : ℕ) (ha : 1 ≤ a) (h : x ^ a = x ^ (a + 1)) :
    x ^ a * x ^ a = x ^ a := by
  rw [← pow_add, stable_pow a ha h a]

namespace P2MHole03_51246772
universe u_1
theorem solution {M : Type u_1} [inst : Monoid M] (E q R : M) (he : E * E = E) (h : q = E * q * R) :
  E * q = q := by
  grind
end P2MHole03_51246772

/-- (iii) Left absorption: if `q` is sandwiched between an idempotent `E` and some `R`,
    then the idempotent collapses: `E*q*R = q` and `E*E = E` imply `E*q = q`.
    Chain: `E*q = E*(E*q*R) = (E*E)*q*R = E*q*R = q`. -/
-- riskiest
lemma abs_left (E q R : M) (he : E * E = E) (h : q = E * q * R) : E * q = q := by
  (first | exact P2MHole03_51246772.solution E q R he h | (apply P2MHole03_51246772.solution <;> assumption))

namespace P2MHole04_924f1b69
universe u_1
theorem solution {M : Type u_1} [inst : Monoid M] (P q R : M) (hr : R * R = R) (h : q = P * q * R) :
  q * R = q := by
  grind
end P2MHole04_924f1b69

/-- (mirror of abs_left) Right absorption: `q = P*q*R` with `R*R = R` implies
    `q*R = q`. Chain: `q*R = (P*q*R)*R = P*q*(R*R) = P*q*R = q`. -/
lemma abs_right (P q R : M) (hr : R * R = R) (h : q = P * q * R) : q * R = q := by
  (first | exact P2MHole04_924f1b69.solution P q R hr h | (apply P2MHole04_924f1b69.solution <;> assumption))

/-- (iv) Extraction (left conjunct): from the absorbed equation `p^a*q = q` and the
    aperiodicity relation `p^a = p^(a+1)` one absorbs one more `p`:
    `q = p^a*q = p^(a+1)*q = (p*p^a)*q = p*(p^a*q) = p*q`. -/
lemma extract_left {p q : M} (a : ℕ) (hE : p ^ a * q = q) (hp : p ^ a = p ^ (a + 1)) :
    q = p * q := by
  have h1 : p ^ (a + 1) * q = p * (p ^ a * q) := by rw [pow_succ', mul_assoc]
  exact (hE.symm).trans (congrArg (· * q) hp) |>.trans h1 |>.trans (congrArg (p * ·) hE)

/-- (v) Extraction (right conjunct): from `q*r^b = q` and `r^b = r^(b+1)` one absorbs
    one more `r`: `q*r = (q*r^b)*r = q*(r^b*r) = q*r^(b+1) = q*r^b = q`. -/
lemma extract_right {q r : M} (b : ℕ) (hF : q * r ^ b = q) (hr : r ^ b = r ^ (b + 1)) :
    q = q * r := by
  have h2 : q * r ^ (b + 1) = q * (r ^ b * r) := by rw [pow_succ]
  have h1 : q * (r ^ b * r) = (q * r ^ b) * r := by rw [← mul_assoc]
  exact (hF.symm).trans (congrArg (q * ·) hr) |>.trans h2 |>.trans h1 |>.trans (congrArg (· * r) hF)

/-
Lee–Santha, *The quantum query complexity of the semigroup product problem*,
arXiv:2609.39974 (held version, sha256 9eec405d…ffb6), Lemma 9 (Sandwich Lemma), p.23:
"Let M be a finite aperiodic monoid. If pqr = q then q = pq and q = qr."
`M` need not be commutative. -/
theorem solution {M : Type*} [Monoid M] [Finite M] (hM : IsAperiodic M) {p q r : M}
    (h : p * q * r = q) : q = p * q ∧ q = q * r := by
  obtain ⟨a, ha, hap⟩ := hM p
  obtain ⟨b, hb, har⟩ := hM r
  have hE : p ^ a * q = q :=
    abs_left (p ^ a) q (r ^ a) (idem_pow a ha hap) (iter_pow h a).symm
  have hF : q * r ^ b = q :=
    abs_right (p ^ b) q (r ^ b) (idem_pow b hb har) (iter_pow h b).symm
  constructor
  · exact extract_left a hE hap
  · exact extract_right b hF har
