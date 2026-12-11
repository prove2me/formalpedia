-- Prove2me | Definitions.hex_3b.hex_fb.Def_RNotes_P2M_PartI_entry_1_7_2_p03_aux
-- name    : RNotes_P2M_PartI_entry_1_7_2_p03_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T15:40:25.065823+00:00
-- url     : https://prove2.me/theorems/3bfbf009-4f29-591b-ae1b-10a0bd12046b
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_7_2_p03_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_7_2_p03_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 27 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_7_2_p03_aux of the rnote repository at latest.

import Mathlib
import Definitions.hex_0e.hex_f7.Def_RamanujanLostNotebook_PartI_ch01_ch1QuadraticProduct
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_1b.hex_0b.Def_RNotes_P2M_PartI_entry_1_4_1_aux
import Definitions.hex_a8.hex_68.Def_RNotes_P2M_PartI_entry_1_7_1_p05_aux
import Definitions.hex_40.hex_a0.Def_RNotes_P2M_PartI_entry_1_7_1_p04_aux
import Definitions.hex_df.hex_d8.Def_RNotes_P2M_PartI_entry_1_7_2_lattice
import Definitions.hex_dc.hex_64.Def_RNotes_P2M_PartI_entry_1_6_1_p03

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Helper lemmas for Entry 1.7.2 (iii)

Step-2 quadratic factorizations and the product identity
`D * E10 * (beta*Pm + alpha*Pp) = E2 * Pp * Pm`.
-/
namespace RamanujanLostNotebook.PartI

open RNotes

/-- Step-2 factorization of `Q(alpha;2,1)`. -/
lemma Qa_eq_step2 (z : ℂ) (hz : ‖z^2‖ < 1) :
    ch1QuadraticProduct z alpha 2 1 =
      qPochhammerInfinity (zeta * z) (z^2) * qPochhammerInfinity (zeta^4 * z) (z^2) := by
  have hfac1 : Multipliable (fun k : ℕ => 1 - zeta * z^(1+2*k)) := by
    refine (qPochhammer_converges (zeta * z) (z^2) hz).multipliable.congr ?_
    intro k
    simp only [qPochhammerFactor, pow_add]
    ring
  have hfac4 : Multipliable (fun k : ℕ => 1 - zeta^4 * z^(1+2*k)) := by
    refine (qPochhammer_converges (zeta^4 * z) (z^2) hz).multipliable.congr ?_
    intro k
    simp only [qPochhammerFactor, pow_add]
    ring
  have hpoch1 : qPochhammerInfinity (zeta * z) (z^2) = ∏' k : ℕ, (1 - zeta * z^(1+2*k)) := by
    rw [qPochhammerInfinity]
    apply tprod_congr
    intro k
    simp only [qPochhammerFactor, pow_add]
    ring
  have hpoch4 : qPochhammerInfinity (zeta^4 * z) (z^2) = ∏' k : ℕ, (1 - zeta^4 * z^(1+2*k)) := by
    rw [qPochhammerInfinity]
    apply tprod_congr
    intro k
    simp only [qPochhammerFactor, pow_add]
    ring
  rw [ch1QuadraticProduct, hpoch1, hpoch4]
  calc
    (∏' k : ℕ, (1 + alpha * z ^ (1 + 2*k) + z ^ (2 * (1 + 2*k))))
        = ∏' k : ℕ, ((1 - zeta * z^(1+2*k)) * (1 - zeta^4 * z^(1+2*k))) := by
          apply tprod_congr
          intro k
          have h := quadratic_alpha (z^(1+2*k))
          rw [show z ^ (2 * (1 + 2*k)) = (z^(1+2*k))^2 by
                rw [show 2*(1+2*k) = (1+2*k)*2 by ring, pow_mul]]
          exact h
    _ = (∏' k : ℕ, (1 - zeta * z^(1+2*k))) * ∏' k : ℕ, (1 - zeta^4 * z^(1+2*k)) :=
          hfac1.tprod_mul hfac4

/-- Step-2 factorization of `Q(-beta;2,1)`. -/
lemma Qb_eq_step2 (z : ℂ) (hz : ‖z^2‖ < 1) :
    ch1QuadraticProduct z (-beta) 2 1 =
      qPochhammerInfinity (-(zeta^2 * z)) (z^2) * qPochhammerInfinity (-(zeta^3 * z)) (z^2) := by
  have hfac2 : Multipliable (fun k : ℕ => 1 - (-(zeta^2 * z)) * (z^2)^k) :=
    (qPochhammer_converges (-(zeta^2 * z)) (z^2) hz).multipliable
  have hfac3 : Multipliable (fun k : ℕ => 1 - (-(zeta^3 * z)) * (z^2)^k) :=
    (qPochhammer_converges (-(zeta^3 * z)) (z^2) hz).multipliable
  have hpoch2 : qPochhammerInfinity (-(zeta^2 * z)) (z^2) = ∏' k : ℕ, (1 - (-(zeta^2 * z)) * (z^2)^k) := by
    rw [qPochhammerInfinity]
    apply tprod_congr
    intro k
    simp only [qPochhammerFactor]
  have hpoch3 : qPochhammerInfinity (-(zeta^3 * z)) (z^2) = ∏' k : ℕ, (1 - (-(zeta^3 * z)) * (z^2)^k) := by
    rw [qPochhammerInfinity]
    apply tprod_congr
    intro k
    simp only [qPochhammerFactor]
  rw [ch1QuadraticProduct, hpoch2, hpoch3]
  calc
    (∏' k : ℕ, (1 + (-beta) * z ^ (1 + 2*k) + z ^ (2 * (1 + 2*k))))
        = ∏' k : ℕ, ((1 - (-(zeta^2 * z)) * (z^2)^k) * (1 - (-(zeta^3 * z)) * (z^2)^k)) := by
          apply tprod_congr
          intro k
          have h := quadratic_beta (-(z^(1+2*k)))
          rw [show 1 + (-beta) * z ^ (1 + 2 * k) + z ^ (2 * (1 + 2 * k))
                = 1 + beta * (-(z^(1+2*k))) + (-(z^(1+2*k)))^2 by ring]
          rw [h]
          rw [show z ^ (1 + 2 * k) = z * (z^2)^k by
                rw [pow_add, pow_mul, pow_one]]
          ring
    _ = (∏' k : ℕ, (1 - (-(zeta^2 * z)) * (z^2)^k)) *
          ∏' k : ℕ, (1 - (-(zeta^3 * z)) * (z^2)^k) :=
          hfac2.tprod_mul hfac3


/-! ## Abbreviations for Entry 1.7.2 (iii) -/

noncomputable def U172 (q : ℂ) : ℂ :=
  RNotes.qPochhammerInfinity q (q^10) *
    RNotes.qPochhammerInfinity (-(q^3)) (q^10) *
      RNotes.qPochhammerInfinity (-(q^7)) (q^10) *
        RNotes.qPochhammerInfinity (q^9) (q^10)

noncomputable def V172 (q : ℂ) : ℂ :=
  RNotes.qPochhammerInfinity (-q) (q^10) *
    RNotes.qPochhammerInfinity (q^3) (q^10) *
      RNotes.qPochhammerInfinity (q^7) (q^10) *
        RNotes.qPochhammerInfinity (-(q^9)) (q^10)

noncomputable def S172 (q : ℂ) : ℂ := RNotes.qPochhammerInfinity (q^10) (q^20)

noncomputable def W172 (q : ℂ) : ℂ := RNotes.qPochhammerInfinity (q^20) (q^20)

noncomputable def H172 (q : ℂ) : ℂ := RNotes.qPochhammerInfinity (q^2) (q^4)

noncomputable def C4172 (q : ℂ) : ℂ := RNotes.qPochhammerInfinity (q^4) (q^4)

noncomputable def E10172 (q : ℂ) : ℂ := RNotes.qPochhammerInfinity (q^10) (q^10)

noncomputable def E2172 (q : ℂ) : ℂ := RNotes.qPochhammerInfinity (q^2) (q^2)

noncomputable def D172 (q : ℂ) : ℂ :=
  ch1QuadraticProduct q alpha 2 1 * ch1QuadraticProduct q (-beta) 2 1

lemma normPow172 (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : 0 < k) : ‖q^k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (ne_of_gt hk)

/-! ## The `ψ` product identities (L3.8c) -/

lemma psi_sq_mul_H (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPsi (q^2) * H172 q = C4172 q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [H172, C4172, p71_thetaPsi_zero]
  · have hq2 : ‖q^2‖ < 1 := normPow172 q hq 2 (by norm_num)
    have hq4 : ‖q^4‖ < 1 := normPow172 q hq 4 (by norm_num)
    have hq8 : ‖q^8‖ < 1 := normPow172 q hq 8 (by norm_num)
    have hjtp := p71_jtpPos q hq0 hq 2 6 (by norm_num)
    simp only [Nat.reduceAdd] at hjtp
    have hH : H172 q =
        RNotes.qPochhammerInfinity (q^2) (q^8) * RNotes.qPochhammerInfinity (q^6) (q^8) := by
      rw [H172]
      have h := RNotes.qPochhammerInfinity_even_odd (q^2) (q^4) hq4
      rw [show (q^4)^2 = q^8 by ring, show q^2 * q^4 = q^6 by ring] at h
      exact h
    have hC : C4172 q =
        RNotes.qPochhammerInfinity (q^4) (q^8) * RNotes.qPochhammerInfinity (q^8) (q^8) := by
      rw [C4172]
      have h := RNotes.qPochhammerInfinity_even_odd (q^4) (q^4) hq4
      rw [show (q^4)^2 = q^8 by ring, show q^4 * q^4 = q^8 by ring] at h
      exact h
    have hsplit : RNotes.qPochhammerInfinity (q^4) (q^8) =
        RNotes.qPochhammerInfinity (q^4) (q^16) * RNotes.qPochhammerInfinity (q^12) (q^16) := by
      have h := RNotes.qPochhammerInfinity_even_odd (q^4) (q^8) hq8
      rw [show (q^8)^2 = q^16 by ring, show q^4 * q^8 = q^12 by ring] at h
      exact h
    have h1 : RNotes.qPochhammerInfinity (-(q^2)) (q^8) *
        RNotes.qPochhammerInfinity (q^2) (q^8) =
        RNotes.qPochhammerInfinity (q^4) (q^16) := by
      have h := RNotes.qPochhammerInfinity_mul_neg (q^2) (q^8) hq8
      rw [show (q^2)^2 = q^4 by ring, show (q^8)^2 = q^16 by ring] at h
      rw [mul_comm]
      exact h
    have h2 : RNotes.qPochhammerInfinity (-(q^6)) (q^8) *
        RNotes.qPochhammerInfinity (q^6) (q^8) =
        RNotes.qPochhammerInfinity (q^12) (q^16) := by
      have h := RNotes.qPochhammerInfinity_mul_neg (q^6) (q^8) hq8
      rw [show (q^6)^2 = q^12 by ring, show (q^8)^2 = q^16 by ring] at h
      rw [mul_comm]
      exact h
    rw [p71_psi_sq, hjtp, hH, hC, hsplit]
    rw [show RNotes.qPochhammerInfinity (-(q^2)) (q^8) * RNotes.qPochhammerInfinity (-(q^6)) (q^8) *
          RNotes.qPochhammerInfinity (q^8) (q^8) *
            (RNotes.qPochhammerInfinity (q^2) (q^8) * RNotes.qPochhammerInfinity (q^6) (q^8))
          = (RNotes.qPochhammerInfinity (-(q^2)) (q^8) * RNotes.qPochhammerInfinity (q^2) (q^8)) *
            (RNotes.qPochhammerInfinity (-(q^6)) (q^8) * RNotes.qPochhammerInfinity (q^6) (q^8)) *
            RNotes.qPochhammerInfinity (q^8) (q^8) by ring]
    rw [h1, h2]

lemma psi_ten_mul_S (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPsi (q^10) * S172 q = W172 q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [S172, W172, p71_thetaPsi_zero]
  · have hq20 : ‖q^20‖ < 1 := normPow172 q hq 20 (by norm_num)
    have hq40 : ‖q^40‖ < 1 := normPow172 q hq 40 (by norm_num)
    have hq80 : ‖q^80‖ < 1 := normPow172 q hq 80 (by norm_num)
    have hpsi : thetaPsi (q^10) = RNotes.ramanujanTheta (q^10) (q^30) :=
      mul_left_cancel₀ hq0 (p71_psi_ten q)
    have hjtp := p71_jtpPos q hq0 hq 10 30 (by norm_num)
    simp only [Nat.reduceAdd] at hjtp
    have hS : S172 q =
        RNotes.qPochhammerInfinity (q^10) (q^40) * RNotes.qPochhammerInfinity (q^30) (q^40) := by
      rw [S172]
      have h := RNotes.qPochhammerInfinity_even_odd (q^10) (q^20) hq20
      rw [show (q^20)^2 = q^40 by ring, show q^10 * q^20 = q^30 by ring] at h
      exact h
    have hW : W172 q =
        RNotes.qPochhammerInfinity (q^20) (q^40) * RNotes.qPochhammerInfinity (q^40) (q^40) := by
      rw [W172]
      have h := RNotes.qPochhammerInfinity_even_odd (q^20) (q^20) hq20
      rw [show (q^20)^2 = q^40 by ring, show q^20 * q^20 = q^40 by ring] at h
      exact h
    have hsplit : RNotes.qPochhammerInfinity (q^20) (q^40) =
        RNotes.qPochhammerInfinity (q^20) (q^80) * RNotes.qPochhammerInfinity (q^60) (q^80) := by
      have h := RNotes.qPochhammerInfinity_even_odd (q^20) (q^40) hq40
      rw [show (q^40)^2 = q^80 by ring, show q^20 * q^40 = q^60 by ring] at h
      exact h
    have h1 : RNotes.qPochhammerInfinity (-(q^10)) (q^40) *
        RNotes.qPochhammerInfinity (q^10) (q^40) =
        RNotes.qPochhammerInfinity (q^20) (q^80) := by
      have h := RNotes.qPochhammerInfinity_mul_neg (q^10) (q^40) hq40
      rw [show (q^10)^2 = q^20 by ring, show (q^40)^2 = q^80 by ring] at h
      rw [mul_comm]
      exact h
    have h2 : RNotes.qPochhammerInfinity (-(q^30)) (q^40) *
        RNotes.qPochhammerInfinity (q^30) (q^40) =
        RNotes.qPochhammerInfinity (q^60) (q^80) := by
      have h := RNotes.qPochhammerInfinity_mul_neg (q^30) (q^40) hq40
      rw [show (q^30)^2 = q^60 by ring, show (q^40)^2 = q^80 by ring] at h
      rw [mul_comm]
      exact h
    rw [hpsi, hjtp, hS, hW, hsplit]
    rw [show RNotes.qPochhammerInfinity (-(q^10)) (q^40) * RNotes.qPochhammerInfinity (-(q^30)) (q^40) *
          RNotes.qPochhammerInfinity (q^40) (q^40) *
            (RNotes.qPochhammerInfinity (q^10) (q^40) * RNotes.qPochhammerInfinity (q^30) (q^40))
          = (RNotes.qPochhammerInfinity (-(q^10)) (q^40) * RNotes.qPochhammerInfinity (q^10) (q^40)) *
            (RNotes.qPochhammerInfinity (-(q^30)) (q^40) * RNotes.qPochhammerInfinity (q^30) (q^40)) *
            RNotes.qPochhammerInfinity (q^40) (q^40) by ring]
    rw [h1, h2]

/-! ## The `E` and `H` product facts (L3.8) -/

lemma E10_eq (q : ℂ) (hq : ‖q‖ < 1) : E10172 q = S172 q * W172 q := by
  have hq10 : ‖q^10‖ < 1 := normPow172 q hq 10 (by norm_num)
  have h := RNotes.qPochhammerInfinity_even_odd (q^10) (q^10) hq10
  rw [E10172, S172, W172]
  rw [show (q^10)^2 = q^20 by ring, show q^10 * q^10 = q^20 by ring] at h
  exact h

lemma E2_eq (q : ℂ) (hq : ‖q‖ < 1) : E2172 q = C4172 q * H172 q := by
  have hq2 : ‖q^2‖ < 1 := normPow172 q hq 2 (by norm_num)
  have h := RNotes.qPochhammerInfinity_even_odd (q^2) (q^2) hq2
  rw [E2172, C4172, H172]
  rw [show (q^2)^2 = q^4 by ring, show q^2 * q^2 = q^4 by ring] at h
  rw [mul_comm]
  exact h

lemma H_eq (q : ℂ) (hq : ‖q‖ < 1) : H172 q = U172 q * V172 q * S172 q := by
  have hq10 : ‖q^10‖ < 1 := normPow172 q hq 10 (by norm_num)
  have hsplit : H172 q =
      RNotes.qPochhammerInfinity (q^2) (q^20) * RNotes.qPochhammerInfinity (q^6) (q^20) *
        RNotes.qPochhammerInfinity (q^10) (q^20) * RNotes.qPochhammerInfinity (q^14) (q^20) *
          RNotes.qPochhammerInfinity (q^18) (q^20) := by
    rw [H172, p71_splitPow q hq 2 4 5 (by norm_num) (by norm_num)]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
      Nat.reduceAdd, Nat.reduceMul]
  have hUV : U172 q * V172 q =
      RNotes.qPochhammerInfinity (q^2) (q^20) * RNotes.qPochhammerInfinity (q^6) (q^20) *
        RNotes.qPochhammerInfinity (q^14) (q^20) * RNotes.qPochhammerInfinity (q^18) (q^20) := by
    have h1 : RNotes.qPochhammerInfinity q (q^10) * RNotes.qPochhammerInfinity (-q) (q^10) =
        RNotes.qPochhammerInfinity (q^2) (q^20) := by
      have h := RNotes.qPochhammerInfinity_mul_neg q (q^10) hq10
      rw [show (q^10)^2 = q^20 by ring] at h
      exact h
    have h3 : RNotes.qPochhammerInfinity (-(q^3)) (q^10) *
        RNotes.qPochhammerInfinity (q^3) (q^10) =
        RNotes.qPochhammerInfinity (q^6) (q^20) := by
      have h := RNotes.qPochhammerInfinity_mul_neg (q^3) (q^10) hq10
      rw [show (q^3)^2 = q^6 by ring, show (q^10)^2 = q^20 by ring] at h
      rw [mul_comm]
      exact h
    have h7 : RNotes.qPochhammerInfinity (-(q^7)) (q^10) *
        RNotes.qPochhammerInfinity (q^7) (q^10) =
        RNotes.qPochhammerInfinity (q^14) (q^20) := by
      have h := RNotes.qPochhammerInfinity_mul_neg (q^7) (q^10) hq10
      rw [show (q^7)^2 = q^14 by ring, show (q^10)^2 = q^20 by ring] at h
      rw [mul_comm]
      exact h
    have h9 : RNotes.qPochhammerInfinity (q^9) (q^10) *
        RNotes.qPochhammerInfinity (-(q^9)) (q^10) =
        RNotes.qPochhammerInfinity (q^18) (q^20) := by
      have h := RNotes.qPochhammerInfinity_mul_neg (q^9) (q^10) hq10
      rw [show (q^9)^2 = q^18 by ring, show (q^10)^2 = q^20 by ring] at h
      exact h
    rw [U172, V172]
    rw [show RNotes.qPochhammerInfinity q (q^10) * RNotes.qPochhammerInfinity (-(q^3)) (q^10) *
          RNotes.qPochhammerInfinity (-(q^7)) (q^10) * RNotes.qPochhammerInfinity (q^9) (q^10) *
          (RNotes.qPochhammerInfinity (-q) (q^10) * RNotes.qPochhammerInfinity (q^3) (q^10) *
            RNotes.qPochhammerInfinity (q^7) (q^10) * RNotes.qPochhammerInfinity (-(q^9)) (q^10))
          = (RNotes.qPochhammerInfinity q (q^10) * RNotes.qPochhammerInfinity (-q) (q^10)) *
            (RNotes.qPochhammerInfinity (-(q^3)) (q^10) * RNotes.qPochhammerInfinity (q^3) (q^10)) *
            (RNotes.qPochhammerInfinity (-(q^7)) (q^10) * RNotes.qPochhammerInfinity (q^7) (q^10)) *
            (RNotes.qPochhammerInfinity (q^9) (q^10) * RNotes.qPochhammerInfinity (-(q^9)) (q^10)) by ring]
    rw [h1, h3, h7, h9]
  rw [hsplit, hUV, S172]
  ring

/-! ## The cross identities (L3.9, L3.10) -/

lemma J1 (q : ℂ) (hq : ‖q‖ < 1) :
    S172 q ^ 2 * (V172 q - U172 q) = 2 * q * U172 q * V172 q := by
  have hplus' : (thetaPsi (q ^ 2) + q * thetaPsi (q ^ 10)) * U172 q = E10172 q := by
    simpa only [U172, E10172, pow_one] using p71_cross_v q hq
  have hminus' : (thetaPsi (q ^ 2) - q * thetaPsi (q ^ 10)) * V172 q = E10172 q := by
    simpa only [V172, E10172, pow_one] using p71_cross_v_neg q hq
  have h2 : 2 * q * thetaPsi (q ^ 10) * U172 q * V172 q =
      E10172 q * (V172 q - U172 q) := by
    linear_combination V172 q * hplus' - U172 q * hminus'
  have hpsiS : thetaPsi (q^10) * S172 q = W172 q := psi_ten_mul_S q hq
  have hW0 : W172 q ≠ 0 := by
    rw [W172]
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (normPow172 q hq 20 (by norm_num)) (normPow172 q hq 20 (by norm_num))
  have hE10 := E10_eq q hq
  have h3 : 2 * q * W172 q * U172 q * V172 q =
      E10172 q * (V172 q - U172 q) * S172 q := by
    have h := congrArg (fun x => x * S172 q) h2
    rw [show (2 * q * thetaPsi (q ^ 10) * U172 q * V172 q) * S172 q =
        2 * q * W172 q * U172 q * V172 q by
          rw [← hpsiS]; ring] at h
    exact h
  have h4 : 2 * q * W172 q * U172 q * V172 q =
      S172 q ^ 2 * W172 q * (V172 q - U172 q) := by
    rw [h3, hE10]; ring
  apply mul_right_cancel₀ hW0
  linear_combination -h4

lemma J2 (q : ℂ) (hq : ‖q‖ < 1) :
    E10172 q * (U172 q + V172 q) = 2 * U172 q * V172 q * C4172 q / H172 q := by
  have hplus' : (thetaPsi (q ^ 2) + q * thetaPsi (q ^ 10)) * U172 q = E10172 q := by
    simpa only [U172, E10172, pow_one] using p71_cross_v q hq
  have hminus' : (thetaPsi (q ^ 2) - q * thetaPsi (q ^ 10)) * V172 q = E10172 q := by
    simpa only [V172, E10172, pow_one] using p71_cross_v_neg q hq
  have h2 : 2 * thetaPsi (q ^ 2) * U172 q * V172 q =
      E10172 q * (U172 q + V172 q) := by
    linear_combination V172 q * hplus' + U172 q * hminus'
  have hpsiH : thetaPsi (q^2) * H172 q = C4172 q := psi_sq_mul_H q hq
  have hH0 : H172 q ≠ 0 := by
    rw [H172]
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (normPow172 q hq 2 (by norm_num)) (normPow172 q hq 4 (by norm_num))
  have h3 : 2 * C4172 q * U172 q * V172 q =
      E10172 q * (U172 q + V172 q) * H172 q := by
    have h := congrArg (fun x => x * H172 q) h2
    rw [show (2 * thetaPsi (q ^ 2) * U172 q * V172 q) * H172 q =
        2 * C4172 q * U172 q * V172 q by
          rw [← hpsiH]; ring] at h
    exact h
  rw [eq_div_iff hH0]
  linear_combination -h3

/-! ## The JTP for D, the twisted lattice identity, and the class products (L3.5, L3.7) -/

lemma D_eq (q : ℂ) (hq2 : ‖q^2‖ < 1) :
    D172 q = RNotes.qPochhammerInfinity (zeta*q) (q^2) *
      RNotes.qPochhammerInfinity (zeta^4*q) (q^2) *
        RNotes.qPochhammerInfinity (-(zeta^2*q)) (q^2) *
          RNotes.qPochhammerInfinity (-(zeta^3*q)) (q^2) := by
  rw [D172, Qa_eq_step2 q hq2, Qb_eq_step2 q hq2]
  ring

lemma L35 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    E2172 q ^ 2 * D172 q =
      RNotes.ramanujanTheta (-zeta*q) (-zeta^4*q) *
        RNotes.ramanujanTheta (zeta^2*q) (zeta^3*q) := by
  have hq2 : ‖q^2‖ < 1 := normPow172 q hq 2 (by norm_num)
  have hprod1 : (-zeta*q) * (-zeta^4*q) = q^2 := by
    rw [show (-zeta*q) * (-zeta^4*q) = zeta^5 * q^2 by ring,
      zeta_primitive.pow_eq_one, one_mul]
  have hprod2 : (zeta^2*q) * (zeta^3*q) = q^2 := by
    rw [show (zeta^2*q) * (zeta^3*q) = zeta^5 * q^2 by ring,
      zeta_primitive.pow_eq_one, one_mul]
  have ha1 : -zeta*q ≠ 0 := mul_ne_zero (neg_ne_zero.mpr zeta_ne_zero) hq0
  have hb1 : -zeta^4*q ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 zeta_ne_zero)) hq0
  have ha2 : zeta^2*q ≠ 0 := mul_ne_zero (pow_ne_zero 2 zeta_ne_zero) hq0
  have hb2 : zeta^3*q ≠ 0 := mul_ne_zero (pow_ne_zero 3 zeta_ne_zero) hq0
  have hab1 : ‖(-zeta*q) * (-zeta^4*q)‖ < 1 := by rw [hprod1]; exact hq2
  have hab2 : ‖(zeta^2*q) * (zeta^3*q)‖ < 1 := by rw [hprod2]; exact hq2
  rw [E2172, D_eq q hq2]
  rw [RNotes.ramanujanTheta_eq_thetaProduct (-zeta*q) (-zeta^4*q) ha1 hb1 hab1,
      RNotes.ramanujanTheta_eq_thetaProduct (zeta^2*q) (zeta^3*q) ha2 hb2 hab2]
  simp only [RNotes.ramanujanThetaProduct]
  simp only [neg_mul, neg_neg]
  have hb1' : -(zeta*q * -(zeta^4*q)) = q^2 := by
    rw [show -(zeta*q * -(zeta^4*q)) = zeta^5 * q^2 by ring]
    rw [zeta_primitive.pow_eq_one, one_mul]
  have hb2' : zeta^2*q * (zeta^3*q) = q^2 := by
    rw [show zeta^2*q * (zeta^3*q) = zeta^5 * q^2 by ring]
    rw [zeta_primitive.pow_eq_one, one_mul]
  rw [hb1', hb2']
  ring

lemma f_q_q9_mul (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    RNotes.ramanujanTheta q (q^9) * RNotes.ramanujanTheta (-(q^3)) (-(q^7)) =
      V172 q * E10172 q ^ 2 := by
  have h1 : RNotes.ramanujanTheta q (q^9) =
      RNotes.qPochhammerInfinity (-q) (q^10) *
        RNotes.qPochhammerInfinity (-(q^9)) (q^10) *
          RNotes.qPochhammerInfinity (q^10) (q^10) := by
    simpa only [Nat.reduceAdd, pow_one] using p71_jtpPos q hq0 hq 1 9 (by norm_num)
  have h2 : RNotes.ramanujanTheta (-(q^3)) (-(q^7)) =
      RNotes.qPochhammerInfinity (q^3) (q^10) *
        RNotes.qPochhammerInfinity (q^7) (q^10) *
          RNotes.qPochhammerInfinity (q^10) (q^10) := by
    simpa only [Nat.reduceAdd] using p71_jtpNeg q hq0 hq 3 7 (by norm_num)
  rw [h1, h2, V172, E10172]
  ring

lemma f_q3_q7_mul (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    RNotes.ramanujanTheta (q^3) (q^7) * RNotes.ramanujanTheta (-q) (-(q^9)) =
      U172 q * E10172 q ^ 2 := by
  have h1 : RNotes.ramanujanTheta (q^3) (q^7) =
      RNotes.qPochhammerInfinity (-(q^3)) (q^10) *
        RNotes.qPochhammerInfinity (-(q^7)) (q^10) *
          RNotes.qPochhammerInfinity (q^10) (q^10) := by
    simpa only [Nat.reduceAdd] using p71_jtpPos q hq0 hq 3 7 (by norm_num)
  have h2 : RNotes.ramanujanTheta (-q) (-(q^9)) =
      RNotes.qPochhammerInfinity q (q^10) *
        RNotes.qPochhammerInfinity (q^9) (q^10) *
          RNotes.qPochhammerInfinity (q^10) (q^10) := by
    simpa only [Nat.reduceAdd, pow_one] using p71_jtpNeg q hq0 hq 1 9 (by norm_num)
  rw [h1, h2, U172, E10172]
  ring

lemma f_q5_q5_mul (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    RNotes.ramanujanTheta (q^5) (q^5) * RNotes.ramanujanTheta (-(q^5)) (-(q^5)) =
      S172 q ^ 2 * E10172 q ^ 2 := by
  have hq10 : ‖q^10‖ < 1 := normPow172 q hq 10 (by norm_num)
  have h1 : RNotes.ramanujanTheta (q^5) (q^5) =
      RNotes.qPochhammerInfinity (-(q^5)) (q^10) *
        RNotes.qPochhammerInfinity (-(q^5)) (q^10) *
          RNotes.qPochhammerInfinity (q^10) (q^10) := by
    simpa only [Nat.reduceAdd] using p71_jtpPos q hq0 hq 5 5 (by norm_num)
  have h2 : RNotes.ramanujanTheta (-(q^5)) (-(q^5)) =
      RNotes.qPochhammerInfinity (q^5) (q^10) *
        RNotes.qPochhammerInfinity (q^5) (q^10) *
          RNotes.qPochhammerInfinity (q^10) (q^10) := by
    simpa only [Nat.reduceAdd] using p71_jtpNeg q hq0 hq 5 5 (by norm_num)
  have hmul : RNotes.qPochhammerInfinity (-(q^5)) (q^10) *
      RNotes.qPochhammerInfinity (q^5) (q^10) =
      RNotes.qPochhammerInfinity (q^10) (q^20) := by
    have h := RNotes.qPochhammerInfinity_mul_neg (q^5) (q^10) hq10
    rw [show (q^5)^2 = q^10 by ring, show (q^10)^2 = q^20 by ring] at h
    rw [mul_comm]
    exact h
  rw [h1, h2]
  rw [show RNotes.qPochhammerInfinity (-(q^5)) (q^10) *
        RNotes.qPochhammerInfinity (-(q^5)) (q^10) *
          RNotes.qPochhammerInfinity (q^10) (q^10) *
        (RNotes.qPochhammerInfinity (q^5) (q^10) *
          RNotes.qPochhammerInfinity (q^5) (q^10) *
            RNotes.qPochhammerInfinity (q^10) (q^10))
        = (RNotes.qPochhammerInfinity (-(q^5)) (q^10) *
            RNotes.qPochhammerInfinity (q^5) (q^10)) *
          (RNotes.qPochhammerInfinity (-(q^5)) (q^10) *
            RNotes.qPochhammerInfinity (q^5) (q^10)) *
          (RNotes.qPochhammerInfinity (q^10) (q^10) *
            RNotes.qPochhammerInfinity (q^10) (q^10)) by ring]
  rw [hmul, S172, E10172]
  ring

lemma L37 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    E2172 q ^ 2 * D172 q =
      E10172 q ^ 2 * (S172 q ^ 2 + q * (alpha * V172 q - beta * U172 q)) := by
  have h35 := L35 q hq hq0
  have hlat := lattice_dissection q hq0 hq
  have h1 := f_q_q9_mul q hq hq0
  have h2 := f_q3_q7_mul q hq hq0
  have h3 := f_q5_q5_mul q hq hq0
  rw [h35]
  rw [hlat]
  linear_combination h3 + (alpha*q) * h1 - (beta*q) * h2

/-! ## T3 (L3.11) -/

lemma T3 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    S172 q ^ 4 - 4 * q^2 * U172 q * V172 q = E2172 q ^ 2 * H172 q ^ 2 / W172 q ^ 2 := by
  have hq2 : ‖q^2‖ < 1 := normPow172 q hq 2 (by norm_num)
  have hA := entry163_euler_A (q^2) hq2 (pow_ne_zero 2 hq0)
  have hA' : E10172 q * (E2172 q ^ 4 * W172 q ^ 2 - C4172 q ^ 2 * E10172 q ^ 4) =
      -4 * q^2 * E2172 q * C4172 q * W172 q ^ 5 := by
    simp only [entry163E] at hA
    rw [show (q^2)^5 = q^10 by ring, show (q^2)^2 = q^4 by ring,
      show (q^2)^10 = q^20 by ring] at hA
    rw [← E10172, ← E2172, ← C4172, ← W172] at hA
    exact hA
  have hE10 := E10_eq q hq
  have hE2 := E2_eq q hq
  have hH := H_eq q hq
  have hS0 : S172 q ≠ 0 := by
    rw [S172]
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (normPow172 q hq 10 (by norm_num)) (normPow172 q hq 20 (by norm_num))
  have hW0 : W172 q ≠ 0 := by
    rw [W172]
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (normPow172 q hq 20 (by norm_num)) (normPow172 q hq 20 (by norm_num))
  have hC0 : C4172 q ≠ 0 := by
    rw [C4172]
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (normPow172 q hq 4 (by norm_num)) (normPow172 q hq 4 (by norm_num))
  -- Divide hA' by C4^2 * W^3 to get W^2 (S^5 - 4 q^2 H) = C4^2 H^4 S.
  have hstep : W172 q ^ 2 * (S172 q ^ 5 - 4 * q^2 * H172 q) =
      C4172 q ^ 2 * H172 q ^ 4 * S172 q := by
    rw [hE10, hE2] at hA'
    have hzero : C4172 q ^ 2 * W172 q ^ 3 *
        (W172 q ^ 2 * (S172 q ^ 5 - 4 * q^2 * H172 q) -
          C4172 q ^ 2 * H172 q ^ 4 * S172 q) = 0 := by
      linear_combination -hA'
    have hfac : C4172 q ^ 2 * W172 q ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hC0) (pow_ne_zero 3 hW0)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hfac)
  rw [eq_div_iff (pow_ne_zero 2 hW0)]
  rw [hE2, hH]
  rw [hH] at hstep
  apply mul_right_cancel₀ hS0
  linear_combination hstep

/-! ## The product identity hprod (L3.12) -/

lemma hprod (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    D172 q * E10172 q * (beta * V172 q + alpha * U172 q) = E2172 q * U172 q * V172 q := by
  have hL37 := L37 q hq hq0
  have hJ1 := J1 q hq
  have hJ2 := J2 q hq
  have hH := H_eq q hq
  have hE10 := E10_eq q hq
  have hE2 := E2_eq q hq
  have hT3 := T3 q hq hq0
  have hS0 : S172 q ≠ 0 := by
    rw [S172]
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (normPow172 q hq 10 (by norm_num)) (normPow172 q hq 20 (by norm_num))
  have hW0 : W172 q ≠ 0 := by
    rw [W172]
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (normPow172 q hq 20 (by norm_num)) (normPow172 q hq 20 (by norm_num))
  have hneg : ∀ k : ℕ, 0 < k → ‖-(q^k)‖ < 1 := by
    intro k hk
    rw [norm_neg]
    exact normPow172 q hq k hk
  have hU0 : U172 q ≠ 0 := by
    rw [U172]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hq
        (normPow172 q hq 10 (by norm_num)))
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hneg 3 (by norm_num))
        (normPow172 q hq 10 (by norm_num))))
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hneg 7 (by norm_num))
        (normPow172 q hq 10 (by norm_num))))
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
        (normPow172 q hq 9 (by norm_num)) (normPow172 q hq 10 (by norm_num)))
  have hV0 : V172 q ≠ 0 := by
    rw [V172]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (by rw [norm_neg]; exact hq)
        (normPow172 q hq 10 (by norm_num)))
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
        (normPow172 q hq 3 (by norm_num)) (normPow172 q hq 10 (by norm_num))))
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
        (normPow172 q hq 7 (by norm_num)) (normPow172 q hq 10 (by norm_num))))
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hneg 9 (by norm_num))
        (normPow172 q hq 10 (by norm_num)))
  have hE20 : E2172 q ≠ 0 := by
    rw [E2172]
    exact qPochhammerInfinity_ne_zero_of_norm_lt_one _ _
      (normPow172 q hq 2 (by norm_num)) (normPow172 q hq 2 (by norm_num))
  have hr : ((Real.sqrt 5 : ℝ) : ℂ)^2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  -- Step 1: the golden split turns the goal into E10^3 [s^2(u+v)/2 + q(u^2-v^2)].
  have h1 : (S172 q ^ 2 + q * (alpha * V172 q - beta * U172 q)) *
      (beta * V172 q + alpha * U172 q) =
      S172 q ^ 2 * (U172 q + V172 q) / 2 + q * (U172 q ^ 2 - V172 q ^ 2) := by
    rw [alpha, beta]
    push_cast
    linear_combination (((Real.sqrt 5 : ℝ) : ℂ) / 2) * hJ1 +
      (q * (U172 q - V172 q) * (U172 q + V172 q) / 4) * hr
  have hstep : E10172 q ^ 2 * (S172 q ^ 2 + q * (alpha * V172 q - beta * U172 q)) *
      E10172 q * (beta * V172 q + alpha * U172 q) =
      E10172 q ^ 3 * (S172 q ^ 2 * (U172 q + V172 q) / 2 + q * (U172 q ^ 2 - V172 q ^ 2)) := by
    rw [show E10172 q ^ 2 * (S172 q ^ 2 + q * (alpha * V172 q - beta * U172 q)) *
        E10172 q * (beta * V172 q + alpha * U172 q) =
        E10172 q ^ 3 * ((S172 q ^ 2 + q * (alpha * V172 q - beta * U172 q)) *
          (beta * V172 q + alpha * U172 q)) by ring]
    rw [h1]
  -- Step 2: E10^3 [s^2(u+v)/2 + q(u^2-v^2)] = E2^3 u v.
  have hred : E10172 q ^ 3 * (S172 q ^ 2 * (U172 q + V172 q) / 2 + q * (U172 q ^ 2 - V172 q ^ 2)) =
      E2172 q ^ 3 * U172 q * V172 q := by
    have hB : S172 q ^ 2 * (U172 q + V172 q) / 2 + q * (U172 q ^ 2 - V172 q ^ 2) =
        (U172 q + V172 q) * (S172 q ^ 4 - 4 * q^2 * U172 q * V172 q) / (2 * S172 q ^ 2) := by
      field_simp
      linear_combination (-2 * q * (U172 q + V172 q)) * hJ1
    rw [hB, hT3]
    have hJ2' : E10172 q * S172 q * (U172 q + V172 q) = 2 * C4172 q := by
      rw [hH] at hJ2
      have hSne : U172 q * V172 q * S172 q ≠ 0 := mul_ne_zero (mul_ne_zero hU0 hV0) hS0
      have h1 : E10172 q * (U172 q + V172 q) * (U172 q * V172 q * S172 q) =
          2 * U172 q * V172 q * C4172 q := by
        rw [eq_div_iff hSne] at hJ2
        exact hJ2
      have h' : U172 q * V172 q * (E10172 q * S172 q * (U172 q + V172 q)) =
          U172 q * V172 q * (2 * C4172 q) := by
        linear_combination h1
      exact mul_left_cancel₀ (mul_ne_zero hU0 hV0) h'
    rw [show E10172 q ^ 3 * ((U172 q + V172 q) * (E2172 q ^ 2 * H172 q ^ 2 / W172 q ^ 2) / (2 * S172 q ^ 2)) =
        E10172 q ^ 3 * (U172 q + V172 q) * E2172 q ^ 2 * H172 q ^ 2 / (2 * S172 q ^ 2 * W172 q ^ 2) by
      field_simp]
    rw [div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hS0)) (pow_ne_zero 2 hW0))]
    have hJ2'' : S172 q * (S172 q * W172 q) * (U172 q + V172 q) = 2 * C4172 q := by
      rw [← hE10]
      rw [mul_comm (S172 q) (E10172 q)]
      exact hJ2'
    rw [hH, hE2, hH, hE10]
    linear_combination (S172 q ^ 5 * W172 q ^ 2 * C4172 q ^ 2 * U172 q ^ 4 * V172 q ^ 4) * hJ2''
  apply mul_right_cancel₀ (pow_ne_zero 2 hE20)
  rw [show D172 q * E10172 q * (beta * V172 q + alpha * U172 q) * E2172 q ^ 2 =
      (E2172 q ^ 2 * D172 q) * E10172 q * (beta * V172 q + alpha * U172 q) by ring]
  rw [hL37]
  rw [hstep]
  rw [show E2172 q * U172 q * V172 q * E2172 q ^ 2 =
      E2172 q ^ 3 * U172 q * V172 q by ring]
  rw [hred]

end RamanujanLostNotebook.PartI


