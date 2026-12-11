-- Prove2me | Definitions.hex_e8.hex_7e.Def_RNotes_P2M_PartI_entry_3_3_1_b2_aux
-- name    : RNotes_P2M_PartI_entry_3_3_1_b2_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T20:38:17.285224+00:00
-- url     : https://prove2.me/theorems/e87e02c4-1af1-57f0-80b8-3092ec8e57d7
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_3_3_1_b2_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_3_3_1_b2_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_3_3_1_b2_aux of the rnote repository at f810ff7f026e32b56f9960d07109ffda1a941ea0.

import Definitions.hex_28.hex_e2.Def_RNotes_P2M_PartI_entry_3_3_1_b1
import Definitions.hex_e5.hex_d0.Def_RNotes_P2M_PartI_entry_3_3_1_c2_aux
import Definitions.hex_c6.hex_5c.Def_RNotes_P2M_PartI_entry_3_3_1_d2_aux
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! Auxiliary lemmas for Entry 3.3.1(b2) (real cube form).

The product identity `ψ(y)E(y) = E(y²)²`, its twisted product, and the
cleared cube identity behind the real statement. -/
namespace RamanujanLostNotebook.PartI

noncomputable section

/-- `thetaPsi` takes real values at real arguments. -/
lemma b2_thetaPsi_real (x : ℝ) :
    thetaPsi (x : ℂ) = ((thetaPsi (x : ℂ)).re : ℂ) := by
  have h : thetaPsi (x : ℂ) =
      ((∑' n : ℕ, (x ^ (n * (n + 1) / 2) : ℝ) : ℝ) : ℂ) := by
    simp only [thetaPsi, Complex.ofReal_tsum, Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

/-- Summability of the `thetaPsi` summand. -/
lemma b2_summable_thetaPsi (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (n * (n + 1) / 2)) := by
  have h := RNotes.summable_thetaNatTerm 1 q hq
  have h' : Summable (fun n : ℕ => RNotes.thetaNatTerm 1 q (n+1)) :=
    h.comp_injective (fun a b hab => Nat.succ.inj hab)
  refine h'.congr ?_
  intro n
  unfold RNotes.thetaNatTerm
  simp only [one_pow, one_mul]
  congr 1
  rw [Nat.choose_two_right]
  simp only [Nat.add_sub_cancel]
  ring

/-- Real summability of the `thetaPsi` summand. -/
lemma b2_summable_real (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    Summable (fun n : ℕ => x ^ (n * (n + 1) / 2)) := by
  have hgeom : Summable (fun n : ℕ => x ^ n) :=
    summable_geometric_of_lt_one hx0.le hx1
  refine Summable.of_nonneg_of_le (fun n => pow_nonneg hx0.le _) (fun n => ?_) hgeom
  refine pow_le_pow_of_le_one hx0.le hx1.le ?_
  have hm : 2 * n ≤ n * (n + 1) := by
    rcases n with _ | k
    · simp
    · nlinarith
  rw [Nat.le_div_iff_mul_le (by norm_num : (0:ℕ) < 2)]
  rw [Nat.mul_comm n 2]
  exact hm

/-- PE: `ψ(y) E(y) = E(y²)²`. -/
lemma b2_PE (y : ℂ) (hy : ‖y‖ < 1) :
    thetaPsi y * eulerF y = eulerF (y^2)^2 := by
  have hpsi : thetaPsi y = RNotes.qPochhammerInfinity (y^2) (y^2) *
      RNotes.qPochhammerInfinity (-y) y := by
    rw [b331_psi_eq, RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct y hy]
  have hE : eulerF y = RNotes.qPochhammerInfinity y (y^2) *
      RNotes.qPochhammerInfinity (y^2) (y^2) := by
    rw [eulerF, qPochInf_eq_qPochhammerInfinity, RNotes.qPochhammerInfinity_even_odd y y hy]
    rw [show y * y = y^2 by ring]
  have hE2 : eulerF (y^2) = RNotes.qPochhammerInfinity (y^2) (y^2) := by
    rw [eulerF, qPochInf_eq_qPochhammerInfinity]
  have heuler : RNotes.qPochhammerInfinity (-y) y * RNotes.qPochhammerInfinity y (y^2) = 1 :=
    b331_euler y hy
  rw [hpsi, hE, hE2]
  linear_combination (RNotes.qPochhammerInfinity (y^2) (y^2))^2 * heuler

/-- Tψ: the twisted `ψ` product. -/
lemma b2_Tpsi (x : ℂ) (hx : ‖x‖ < 1) :
    thetaPsi x * thetaPsi (e331c2_omega*x) * thetaPsi (e331c2_omega^2*x) * thetaPsi (x^9) =
      thetaPsi (x^3)^4 := by
  have hpow (y : ℂ) (hy : ‖y‖ < 1) (n : ℕ) (hn : n ≠ 0) : ‖y ^ n‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg y) hy hn
  have hωx : ‖e331c2_omega*x‖ < 1 := by rw [norm_mul, e331c2_omega_norm, one_mul]; exact hx
  have hω2norm : ‖e331c2_omega^2‖ = 1 := by
    rw [norm_pow, e331c2_omega_norm]; norm_num
  have hω2x : ‖e331c2_omega^2*x‖ < 1 := by rw [norm_mul, hω2norm, one_mul]; exact hx
  have hEne (y : ℂ) (hy : ‖y‖ < 1) : eulerF y ≠ 0 := by
    rw [eulerF, qPochInf_eq_qPochhammerInfinity]; exact b331_qpi_ne_zero y y hy hy
  have h1 := b2_PE x hx
  have h2 := b2_PE (e331c2_omega*x) hωx
  have h3 := b2_PE (e331c2_omega^2*x) hω2x
  have h4 := b2_PE (x^3) (hpow x hx 3 (by norm_num))
  have h5 := b2_PE (x^9) (hpow x hx 9 (by norm_num))
  rw [show (e331c2_omega*x)^2 = e331c2_omega^2*x^2 by ring] at h2
  rw [show (e331c2_omega^2*x)^2 = e331c2_omega*x^2 by
    linear_combination e331c2_omega * x^2 * e331c2_omega_pow3] at h3
  rw [show (x^3)^2 = x^6 by ring] at h4
  rw [show (x^9)^2 = x^18 by ring] at h5
  have hA := e331c2_hC4gen x hx
  have hB := e331c2_hC4gen (x^2) (hpow x hx 2 (by norm_num))
  rw [show (x^2)^3 = x^6 by ring, show (x^2)^9 = x^18 by ring] at hB
  have hmain : (thetaPsi x * thetaPsi (e331c2_omega*x) * thetaPsi (e331c2_omega^2*x) *
      thetaPsi (x^9)) * (eulerF x * eulerF (e331c2_omega*x) *
        eulerF (e331c2_omega^2*x) * eulerF (x^9)) =
      (thetaPsi (x^3)^4) * (eulerF (x^3))^4 := by
    calc
      (thetaPsi x * thetaPsi (e331c2_omega*x) * thetaPsi (e331c2_omega^2*x) *
          thetaPsi (x^9)) * (eulerF x * eulerF (e331c2_omega*x) *
            eulerF (e331c2_omega^2*x) * eulerF (x^9))
        = (thetaPsi x * eulerF x) * (thetaPsi (e331c2_omega*x) * eulerF (e331c2_omega*x)) *
          (thetaPsi (e331c2_omega^2*x) * eulerF (e331c2_omega^2*x)) *
          (thetaPsi (x^9) * eulerF (x^9)) := by ring
      _ = (eulerF (x^2)^2) * (eulerF (e331c2_omega^2*x^2)^2) *
          (eulerF (e331c2_omega*x^2)^2) * (eulerF (x^18)^2) := by rw [h1, h2, h3, h5]
      _ = (eulerF (x^2) * eulerF (e331c2_omega^2*x^2) *
          eulerF (e331c2_omega*x^2) * eulerF (x^18))^2 := by ring
      _ = (eulerF (x^6)^4)^2 := by
        rw [show eulerF (x^2) * eulerF (e331c2_omega^2*x^2) *
            eulerF (e331c2_omega*x^2) * eulerF (x^18) =
            eulerF (x^2) * eulerF (e331c2_omega*x^2) *
              eulerF (e331c2_omega^2*x^2) * eulerF (x^18) by ring, hB]
      _ = (thetaPsi (x^3) * eulerF (x^3))^4 := by rw [h4]; ring
      _ = (thetaPsi (x^3)^4) * (eulerF (x^3))^4 := by ring
  rw [hA] at hmain
  exact mul_right_cancel₀ (pow_ne_zero 4 (hEne (x^3) (hpow x hx 3 (by norm_num)))) hmain

/-- The cleared form of the b1 identity. -/
lemma b2_cleared (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    (1 + ch03Cubic x) * x * thetaPsi (x^9) = ch03Cubic x * thetaPsi x := by
  have hb1 := (entry_3_3_1_b1 x hx hx0).2.2.2.2.2
  have hGne : ch03Cubic x ≠ 0 := (entry_3_3_1_b1 x hx hx0).1
  have hpsi9 : x * thetaPsi (x^9) ≠ 0 := (entry_3_3_1_b1 x hx hx0).2.2.1
  have hV : 1 / ch03Cubic x + 1 = thetaPsi x / (x * thetaPsi (x^9)) := by
    linear_combination hb1
  have hV2 : (1 + ch03Cubic x) / ch03Cubic x = thetaPsi x / (x * thetaPsi (x^9)) := by
    rw [← hV]
    field_simp [hGne]
  have h := hV2
  rw [div_eq_iff hGne] at h
  have hdiv : thetaPsi x / (x * thetaPsi (x^9)) * (x * thetaPsi (x^9)) = thetaPsi x :=
    div_mul_cancel₀ _ hpsi9
  linear_combination (x * thetaPsi (x^9)) * h + ch03Cubic x * hdiv

/-- The ω-twist of the cleared b1 identity. -/
lemma b2_twist1 (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    (1 + e331c2_omega * ch03Cubic x) * x * thetaPsi (x^9) =
      ch03Cubic x * thetaPsi (e331c2_omega*x) := by
  have hωx : ‖e331c2_omega*x‖ < 1 := by
    rw [norm_mul, e331c2_omega_norm, one_mul]; exact hx
  have h := b2_cleared (e331c2_omega*x) hωx (mul_ne_zero e331c2_omega_ne hx0)
  rw [e331c2_hC2 x hx] at h
  have hω9 : e331c2_omega^9 = 1 := by
    rw [show e331c2_omega^9 = (e331c2_omega^3)^3 by ring, e331c2_omega_pow3, one_pow]
  rw [show (e331c2_omega*x)^9 = x^9 by rw [mul_pow, hω9, one_mul]] at h
  have h' : e331c2_omega *
      ((1 + e331c2_omega * ch03Cubic x) * x * thetaPsi (x^9))
      = e331c2_omega * (ch03Cubic x * thetaPsi (e331c2_omega*x)) := by
    linear_combination h
  exact mul_left_cancel₀ e331c2_omega_ne h'

/-- The ω²-twist of the cleared b1 identity. -/
lemma b2_twist2 (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    (1 + e331c2_omega^2 * ch03Cubic x) * x * thetaPsi (x^9) =
      ch03Cubic x * thetaPsi (e331c2_omega^2*x) := by
  have hω2norm : ‖e331c2_omega^2‖ = 1 := by
    rw [norm_pow, e331c2_omega_norm]; norm_num
  have hω2x : ‖e331c2_omega^2*x‖ < 1 := by
    rw [norm_mul, hω2norm, one_mul]; exact hx
  have hωx : ‖e331c2_omega*x‖ < 1 := by
    rw [norm_mul, e331c2_omega_norm, one_mul]; exact hx
  have hc2 : ch03Cubic (e331c2_omega^2*x) = e331c2_omega^2 * ch03Cubic x := by
    rw [show e331c2_omega^2*x = e331c2_omega*(e331c2_omega*x) by ring,
      e331c2_hC2 (e331c2_omega*x) hωx, e331c2_hC2 x hx]; ring
  have h := b2_cleared (e331c2_omega^2*x) hω2x
    (mul_ne_zero (pow_ne_zero 2 e331c2_omega_ne) hx0)
  rw [hc2] at h
  have hω2pow9 : (e331c2_omega^2)^9 = 1 := by
    rw [← pow_mul, show 2*9 = 18 by norm_num,
      show e331c2_omega^18 = (e331c2_omega^3)^6 by ring, e331c2_omega_pow3, one_pow]
  rw [show (e331c2_omega^2*x)^9 = x^9 by rw [mul_pow, hω2pow9, one_mul]] at h
  have h' : e331c2_omega^2 *
      ((1 + e331c2_omega^2 * ch03Cubic x) * x * thetaPsi (x^9))
      = e331c2_omega^2 * (ch03Cubic x * thetaPsi (e331c2_omega^2*x)) := by
    linear_combination h
  exact mul_left_cancel₀ (pow_ne_zero 2 e331c2_omega_ne) h'

/-- The product of the three factors. -/
lemma b2_product (x : ℂ) :
    (1 + ch03Cubic x) * (1 + e331c2_omega * ch03Cubic x) *
      (1 + e331c2_omega^2 * ch03Cubic x) = 1 + ch03Cubic x^3 := by
  linear_combination (ch03Cubic x + ch03Cubic x^2 * e331c2_omega) *
      e331c2_omega_sq_add + ch03Cubic x^3 * e331c2_omega_pow3

/-- B2: the cleared cube identity. -/
lemma b2_B2 (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    (1 + ch03Cubic x^3) * x^3 * thetaPsi (x^9)^4 =
      ch03Cubic x^3 * thetaPsi (x^3)^4 := by
  have h1 := b2_cleared x hx hx0
  have h2 := b2_twist1 x hx hx0
  have h3 := b2_twist2 x hx hx0
  have hprod := b2_product x
  have hT := b2_Tpsi x hx
  have h12 : ((1 + ch03Cubic x) * (1 + e331c2_omega * ch03Cubic x)) *
      (x * thetaPsi (x^9))^2 =
      (ch03Cubic x * thetaPsi x) * (ch03Cubic x * thetaPsi (e331c2_omega*x)) := by
    linear_combination h1 *
        ((1 + e331c2_omega * ch03Cubic x) * (x * thetaPsi (x^9)))
      + h2 * (ch03Cubic x * thetaPsi x)
  have h123 : ((1 + ch03Cubic x) * (1 + e331c2_omega * ch03Cubic x) *
      (1 + e331c2_omega^2 * ch03Cubic x)) * (x * thetaPsi (x^9))^3 =
      (ch03Cubic x * thetaPsi x) * (ch03Cubic x * thetaPsi (e331c2_omega*x)) *
        (ch03Cubic x * thetaPsi (e331c2_omega^2*x)) := by
    linear_combination h12 *
        ((1 + e331c2_omega^2 * ch03Cubic x) * (x * thetaPsi (x^9)))
      + h3 * ((ch03Cubic x * thetaPsi x) * (ch03Cubic x * thetaPsi (e331c2_omega*x)))
  have hmul : (1 + ch03Cubic x^3) * (x * thetaPsi (x^9))^3 =
      ch03Cubic x^3 * (thetaPsi x * thetaPsi (e331c2_omega*x) *
        thetaPsi (e331c2_omega^2*x)) := by
    rw [hprod] at h123
    linear_combination h123
  have hfinal : (1 + ch03Cubic x^3) * x^3 * thetaPsi (x^9)^4 =
      ch03Cubic x^3 * thetaPsi (x^3)^4 := by
    linear_combination (thetaPsi (x^9)) * hmul + (ch03Cubic x^3) * hT
  exact hfinal

end
end RamanujanLostNotebook.PartI


