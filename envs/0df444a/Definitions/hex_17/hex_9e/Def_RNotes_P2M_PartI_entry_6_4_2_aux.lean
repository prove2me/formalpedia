-- Prove2me | Definitions.hex_17.hex_9e.Def_RNotes_P2M_PartI_entry_6_4_2_aux
-- name    : RNotes_P2M_PartI_entry_6_4_2_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:12:38.818663+00:00
-- url     : https://prove2.me/theorems/179e3198-05ad-5de2-adcb-0760c5743287
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_6_4_2_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_6_4_2_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_6_4_2_aux of the rnote repository at d8d674d3.

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_67.hex_7c.Def_RamanujanLostNotebook_PartI_ch06_ch6P
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_ea.hex_12.Def_RNotes_P2M_PartI_lemma_6_4_1_i
import Definitions.hex_d3.hex_7b.Def_RNotes_P2M_PartI_lemma_6_4_1_ii
import Definitions.hex_0d.hex_27.Def_RNotes_P2M_PartI_lemma_6_2_1_iii
import Definitions.hex_66.hex_5f.Def_RNotes_P2M_PartI_lemma_6_4_2_i
import Definitions.hex_f9.hex_cb.Def_RNotes_P2M_PartI_entry_6_2_1_aux
import Definitions.hex_e0.hex_93.Def_RNotes_P2M_PartI_entry_6_3_1_i_aux
import Definitions.hex_ff.hex_02.Def_RNotes_P2M_PartI_theorem_6_4_1_aux
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

namespace RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped BigOperators Topology

/-- Equivalence transformation for continuants. If the partial numerators and
denominators are scaled by `r` (with an extra shift `c` in the initial
denominator), then the continuants are related by a common factor `R` and the
shift. -/
theorem ch6Continuants_equiv (u d u' d' r : ℕ → ℂ) (c : ℂ)
    (hu : ∀ n, u (n+1) = r (n+1) * r n * u' (n+1))
    (hd : ∀ n, d (n+1) = r (n+1) * d' (n+1))
    (hd0 : d 0 = r 0 * d' 0 + c) (n : ℕ) :
    let C := ch6Continuants u d n; let C' := ch6Continuants u' d' n
    let R := ∏ j ∈ Finset.range n, r (j+1)
    C.1.2 = R * (r 0 * C'.1.2 + c * C'.2.2) ∧ C.2.2 = R * C'.2.2 ∧
    r n * C.1.1 = R * (r 0 * C'.1.1 + c * C'.2.1) ∧ r n * C.2.1 = R * C'.2.1 := by
  induction n with
  | zero =>
    simp [ch6Continuants, hd0]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    change (ch6Continuants u d (n+1)).1.2 =
        (∏ j ∈ Finset.range (n+1), r (j+1)) *
          (r 0 * (ch6Continuants u' d' (n+1)).1.2 +
            c * (ch6Continuants u' d' (n+1)).2.2) ∧
      (ch6Continuants u d (n+1)).2.2 =
        (∏ j ∈ Finset.range (n+1), r (j+1)) *
          (ch6Continuants u' d' (n+1)).2.2 ∧
      r (n+1) * (ch6Continuants u d (n+1)).1.1 =
        (∏ j ∈ Finset.range (n+1), r (j+1)) *
          (r 0 * (ch6Continuants u' d' (n+1)).1.1 +
            c * (ch6Continuants u' d' (n+1)).2.1) ∧
      r (n+1) * (ch6Continuants u d (n+1)).2.1 =
        (∏ j ∈ Finset.range (n+1), r (j+1)) *
          (ch6Continuants u' d' (n+1)).2.1
    rw [ch6Continuants, ch6Continuants, Finset.prod_range_succ]
    simp only [Prod.fst, Prod.snd]
    rw [hu n, hd n]
    constructor
    · linear_combination (r (n+1) * d' (n+1)) * h1 + (r (n+1) * u' (n+1)) * h3
    constructor
    · linear_combination (r (n+1) * d' (n+1)) * h2 + (r (n+1) * u' (n+1)) * h4
    constructor
    · linear_combination r (n+1) * h1
    · linear_combination r (n+1) * h2

/-- The left tail sequence of Entry 6.4.2: `T 0 = P(x0, γ, 0)`,
`T (m+1) = P(c0, γ q^m, 0)`. -/
noncomputable def e642LeftTail (x0 c0 γ q : ℂ) : ℕ → ℂ
  | 0 => ch6P x0 γ 0 q
  | m+1 => ch6P c0 (γ * q^m) 0 q

/-- The right tail sequence of Entry 6.4.2: `T 0 = P(x0, γ, 0)`,
`T (m+1) = P(x0 q^(m+1), γ q^m, 0)`. -/
noncomputable def e642RightTail (x0 γ q : ℂ) : ℕ → ℂ
  | 0 => ch6P x0 γ 0 q
  | m+1 => ch6P (x0 * q^(m+1)) (γ * q^m) 0 q

/-- The left tail satisfies the step-1 recurrence with partial numerators `c0` and
denominators `1` (at zero) and `1 - x0 q + γ q^n` (at `n ≥ 1`). -/
theorem e642LeftTail_rec (x0 c0 γ q : ℂ) (hq : ‖q‖ < 1)
    (hc : ∀ k : ℕ, 1 + γ * q^(k+1) ≠ 0)
    (hx0 : x0 * q = c0) (n : ℕ) :
    e642LeftTail x0 c0 γ q n =
      (if n = 0 then 1 else 1 - x0*q + γ*q^n) * e642LeftTail x0 c0 γ q (n+1) +
      c0 * e642LeftTail x0 c0 γ q (n+2) := by
  cases n with
  | zero =>
    have h := (lemma_6_4_1_i x0 γ 0 q hq hc).2
    simp only [e642LeftTail, if_true, pow_zero, pow_one, mul_one, one_mul, zero_mul,
      add_zero, mul_zero, hx0] at h ⊢
    exact h
  | succ m =>
    have hm : ∀ k : ℕ, 1 + (γ * q^m) * q^(k+1) ≠ 0 := by
      intro k
      rw [show (γ * q^m) * q^(k+1) = γ * q^(m+k+1) by rw [pow_add]; ring]
      exact hc (m+k)
    have h := (lemma_6_4_1_ii x0 (γ * q^m) 0 q hq hm).2
    have hp1 : (γ * q^m) * q = γ * q^(m+1) := by rw [pow_succ']; ring
    have hp2 : (γ * q^m) * q^2 = γ * q^(m+2) := by rw [pow_add]; ring
    simp only [e642LeftTail, Nat.succ_ne_zero, if_false, pow_zero, mul_one, one_mul,
      zero_mul, add_zero, mul_zero, hx0, hp1, hp2] at h ⊢
    exact h

/-- The right tail satisfies the step-1 recurrence with partial numerators
`-x0 γ q^(2n)` and denominators `1 + x0 q` (at zero) and `1 + q^n (x0 q + γ)`
(at `n ≥ 1`). -/
theorem e642RightTail_rec (x0 γ q : ℂ) (hq : ‖q‖ < 1)
    (hc : ∀ k : ℕ, 1 + γ * q^(k+1) ≠ 0) (n : ℕ) :
    e642RightTail x0 γ q n =
      (if n = 0 then 1 + x0*q else 1 + q^n*(x0*q + γ)) * e642RightTail x0 γ q (n+1) +
      (0*q^(n+1) - x0*γ*q^(2*(n+1))) * e642RightTail x0 γ q (n+2) := by
  cases n with
  | zero =>
    have h1 := (lemma_6_4_1_i x0 γ 0 q hq hc).2
    have h2 := (lemma_6_2_1_iii (x0*q) γ 0 q hq hc).2
    have hp1 : (x0*q)*q = x0*q^2 := by ring
    have hp2 : (γ*q)*q = γ*q^2 := by ring
    simp only [e642RightTail, if_true, pow_zero, pow_one, Nat.zero_add, mul_one, one_mul,
      zero_mul, add_zero, mul_zero, sub_zero, hp1, hp2] at h1 h2 ⊢
    linear_combination h1 - (x0*q) * h2
  | succ m =>
    have hm : ∀ k : ℕ, 1 + (γ * q^m) * q^(k+1) ≠ 0 := by
      intro k
      rw [show (γ * q^m) * q^(k+1) = γ * q^(m+k+1) by rw [pow_add]; ring]
      exact hc (m+k)
    have h2 := (lemma_6_2_1_iii (x0*q^(m+1)) (γ*q^m) 0 q hq hm).2
    have h3 := (lemma_6_4_2_i (x0*q^(m+1)) (γ*q^m) 0 q hq hm).2
    have hp1 : (x0*q^(m+1))*q = x0*q^(m+2) := by rw [pow_succ']; ring
    have hp2 : (γ*q^m)*q = γ*q^(m+1) := by rw [pow_succ']; ring
    have hp3 : (x0*q^(m+1))*q^2 = x0*q^(m+3) := by rw [pow_add]; ring
    have hp4 : (γ*q^m)*q^2 = γ*q^(m+2) := by rw [pow_add]; ring
    have hp5 : (x0*q^(m+1))*(γ*q^m)*q^3 = x0*γ*q^(2*m+4) := by
      rw [show (x0*q^(m+1))*(γ*q^m) = x0*γ*q^(2*m+1) by rw [pow_add]; ring]
      rw [pow_add]; ring
    have hd : 1 + q^(m+1)*(x0*q + γ) = 1 + (x0*q^(m+1))*q + (γ*q^m)*q := by
      rw [hp1, hp2]; ring
    simp only [e642RightTail, Nat.succ_ne_zero, if_false, pow_zero, mul_one, one_mul,
      zero_mul, add_zero, mul_zero, sub_zero, hp1, hp2, hp3, hp4, hp5, hd] at h2 h3 ⊢
    linear_combination h2 + h3

/-- The left tail tends to `qPochhammerInfinity (-c0 q) q`. -/
theorem e642LeftTail_lim (x0 c0 γ q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hc : ∀ k : ℕ, 1 + γ * q^(k+1) ≠ 0)
    (hx0 : x0 * q = c0) (hc0 : ‖c0‖ < 1) :
    Tendsto (e642LeftTail x0 c0 γ q) atTop (𝓝 (qPochhammerInfinity (-c0 * q) q)) := by
  have h := ch641_tail_limit (c0/q) γ 0 q hq hc (by rw [div_mul_cancel₀ c0 hq0]; exact hc0)
  have hlim : Tendsto (fun n : ℕ => ch6P c0 (γ * q^n) 0 q) atTop
      (𝓝 (qPochhammerInfinity (-c0 * q) q)) := by
    simpa [div_mul_cancel₀ c0 hq0, zero_mul] using h
  have hshift : Tendsto (fun n : ℕ => e642LeftTail x0 c0 γ q (n+1)) atTop
      (𝓝 (qPochhammerInfinity (-c0 * q) q)) := by
    simpa [e642LeftTail] using hlim
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift

/-- The right tail tends to `1`. -/
theorem e642RightTail_lim (x0 γ q : ℂ) (hq : ‖q‖ < 1)
    (hc : ∀ k : ℕ, 1 + γ * q^(k+1) ≠ 0) :
    Tendsto (e642RightTail x0 γ q) atTop (𝓝 1) := by
  have htail := e621_tail_lim (x0*q) γ 0 q hq hc
  have hcomp : Tendsto (fun n : ℕ => ch6Tail (x0*q) γ 0 q (2*n)) atTop (𝓝 1) :=
    htail.comp (tendsto_atTop_atTop.2 (fun N => ⟨2*N, fun n hn => by omega⟩))
  have hshift : Tendsto (fun n : ℕ => e642RightTail x0 γ q (n+1)) atTop (𝓝 1) := by
    have heq : (fun n : ℕ => e642RightTail x0 γ q (n+1)) =
        (fun n : ℕ => ch6Tail (x0*q) γ 0 q (2*n)) := by
      funext n
      simp only [e642RightTail, ch6Tail]
      rw [if_pos (show (2*n) % 2 = 0 by omega), show (2*n)/2 = n by omega]
      rw [show (x0*q) * q^n = x0 * q^(n+1) by rw [pow_succ']; ring,
        show (0:ℂ) * q^(2*n) = 0 by ring]
    rw [heq]
    exact hcomp
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift

end RamanujanLostNotebook.PartI


