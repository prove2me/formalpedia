-- Prove2me | Definitions.hex_97.hex_47.Def_RNotes_P2M_PartI_theorem_3_4_1_e_aux
-- name    : RNotes_P2M_PartI_theorem_3_4_1_e_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:13:03.758291+00:00
-- url     : https://prove2.me/theorems/9747a230-a5d0-53e9-8485-0cec51ffa5cf
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_3_4_1_e_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_3_4_1_e_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_3_4_1_e_aux of the rnote repository at 0b235231.

import Definitions.hex_73.hex_4c.Def_RNotes_P2M_PartI_cubic_cf_theta_r3
import Definitions.hex_03.hex_7d.Def_RNotes_P2M_PartI_cubic_cf_ratio_r2
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

set_option maxHeartbeats 1000000
open Filter Topology
open scoped BigOperators

namespace RamanujanLostNotebook.PartI

/-! ## Residue splits of bilateral sums -/

lemma b331_tsum_split (m : ℕ) [NeZero m] (F : ℤ → ℂ) (hF : Summable F) :
    ∑' n, F n = ∑' k : ℤ, ∑ i : Fin m, F (k * (m:ℤ) + ((i:ℕ):ℤ)) := by
  have hs : Summable (fun p : ℤ × Fin m => F ((Int.divModEquiv m).symm p)) :=
    hF.comp_injective (Int.divModEquiv m).symm.injective
  rw [← (Int.divModEquiv m).symm.tsum_eq F, hs.tsum_prod]
  apply tsum_congr
  intro k
  rw [tsum_fintype]
  rfl

lemma b331_tsum_split2 (F : ℤ → ℂ) (hF : Summable F) :
    ∑' n, F n = ∑' k : ℤ, F (k*2) + ∑' k : ℤ, F (k*2+1) := by
  have h0 : Summable (fun k : ℤ => F (k*2)) :=
    hF.comp_injective (i := fun k : ℤ => k*2) (fun a b (h : a*2 = b*2) => by omega)
  have h1 : Summable (fun k : ℤ => F (k*2+1)) :=
    hF.comp_injective (i := fun k : ℤ => k*2+1) (fun a b (h : a*2+1 = b*2+1) => by omega)
  rw [b331_tsum_split 2 F hF, ← h0.tsum_add h1]
  apply tsum_congr
  intro k
  rw [Fin.sum_univ_two]
  norm_num

lemma b331_tsum_split3 (F : ℤ → ℂ) (hF : Summable F) :
    ∑' n, F n = ∑' k : ℤ, F (k*3) + ∑' k : ℤ, F (k*3+1) + ∑' k : ℤ, F (k*3+2) := by
  have h0 : Summable (fun k : ℤ => F (k*3)) :=
    hF.comp_injective (i := fun k : ℤ => k*3) (fun a b (h : a*3 = b*3) => by omega)
  have h1 : Summable (fun k : ℤ => F (k*3+1)) :=
    hF.comp_injective (i := fun k : ℤ => k*3+1) (fun a b (h : a*3+1 = b*3+1) => by omega)
  have h2 : Summable (fun k : ℤ => F (k*3+2)) :=
    hF.comp_injective (i := fun k : ℤ => k*3+2) (fun a b (h : a*3+2 = b*3+2) => by omega)
  rw [b331_tsum_split 3 F hF, ← h0.tsum_add h1, ← (h0.add h1).tsum_add h2]
  apply tsum_congr
  intro k
  rw [Fin.sum_univ_three]
  norm_num

/-! ## ψ and f(x³,x⁶) as zpow series -/

lemma b331_psi_eq (z : ℂ) : thetaPsi z = RNotes.PartII.Chapter01.Entry_1_6_6.psi z := by
  unfold thetaPsi RNotes.PartII.Chapter01.Entry_1_6_6.psi
    RNotes.PartII.Chapter01.Entry_1_6_6.psiTerm
  apply tsum_congr
  intro n
  have ht := RNotesQseries.two_mul_triangular n
  have he : n * (n+1) / 2 = RNotesQseries.triangular n := by omega
  rw [he]

lemma b331_psi_term (z : ℂ) (hz : z ≠ 0) (n : ℤ) :
    RNotes.ramanujanThetaTerm (z^3) z n = z ^ (2*n*n + n) := by
  rw [RNotes.thetaTerm_eq_jacobiTerm_of_sq (z^3) z (z^2) (pow_ne_zero 3 hz) hz (by ring) n]
  rw [show z^3 / z^2 = z by rw [div_eq_iff (pow_ne_zero 2 hz)]; ring]
  rw [← zpow_natCast z 2, ← zpow_mul, ← zpow_add₀ hz]
  congr 1
  push_cast
  ring

lemma b331_psi_int (z : ℂ) (hz : z ≠ 0) (hz1 : ‖z‖ < 1) :
    Summable (fun n : ℤ => z ^ (2*n*n + n)) ∧
      thetaPsi z = ∑' n : ℤ, z ^ (2*n*n + n) := by
  have hzz : ‖z^3 * z‖ < 1 := by
    rw [show z^3 * z = z^4 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz1 (by norm_num)
  have hs : Summable (RNotes.ramanujanThetaTerm (z^3) z) :=
    RNotes.thetaSummable_of_norm_mul_lt_one (z^3) z hzz
  refine ⟨hs.congr (b331_psi_term z hz), ?_⟩
  rw [b331_psi_eq, RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_theta]
  unfold RNotes.ramanujanTheta
  exact tsum_congr (b331_psi_term z hz)

lemma b331_f_term (y : ℂ) (hy : y ≠ 0) (n : ℤ) :
    RNotes.ramanujanThetaTerm ((y^2)^3) ((y^2)^6) n = y ^ (9*n*n - 3*n) := by
  rw [RNotes.thetaTerm_eq_jacobiTerm_of_sq ((y^2)^3) ((y^2)^6) (y^9)
    (pow_ne_zero 3 (pow_ne_zero 2 hy)) (pow_ne_zero 6 (pow_ne_zero 2 hy)) (by ring) n]
  have h1 : (y^2)^3 / y^9 = y ^ (-3 : ℤ) := by
    have h6 : ((y^2)^3 : ℂ) = y^(6:ℤ) := by
      rw [show ((y^2)^3 : ℂ) = y^6 by ring]; exact (zpow_natCast y 6).symm
    have h9 : (y^9 : ℂ) = y^(9:ℤ) := (zpow_natCast y 9).symm
    rw [h6, h9, ← zpow_sub₀ hy]
    norm_num
  rw [h1, ← zpow_mul, ← zpow_natCast y 9, ← zpow_mul, ← zpow_add₀ hy]
  congr 1
  push_cast
  ring

lemma b331_f_split (z : ℂ) (hz : z ≠ 0) (hz1 : ‖z‖ < 1) :
    RNotes.ramanujanTheta (z^3) (z^6) =
      ∑' k : ℤ, z ^ (18*k*k - 3*k) + ∑' k : ℤ, z ^ (18*k*k + 15*k + 3) := by
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
  have hy : y ≠ 0 := by rintro rfl; exact hz (by ring)
  have hab : ‖(y^2)^3 * (y^2)^6‖ < 1 := by
    rw [show (y^2)^3 * (y^2)^6 = (y^2)^9 by ring, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz1 (by norm_num)
  have hs : Summable (RNotes.ramanujanThetaTerm ((y^2)^3) ((y^2)^6)) :=
    RNotes.thetaSummable_of_norm_mul_lt_one _ _ hab
  have he : ∀ k : ℤ, RNotes.ramanujanThetaTerm ((y^2)^3) ((y^2)^6) (k*2) =
      (y^2) ^ (18*k*k - 3*k) := by
    intro k
    rw [b331_f_term y hy, ← zpow_natCast y 2, ← zpow_mul]
    congr 1; push_cast; ring
  have ho : ∀ k : ℤ, RNotes.ramanujanThetaTerm ((y^2)^3) ((y^2)^6) (k*2+1) =
      (y^2) ^ (18*k*k + 15*k + 3) := by
    intro k
    rw [b331_f_term y hy, ← zpow_natCast y 2, ← zpow_mul]
    congr 1; push_cast; ring
  unfold RNotes.ramanujanTheta
  rw [b331_tsum_split2 (RNotes.ramanujanThetaTerm ((y^2)^3) ((y^2)^6)) hs]
  simp only [he, ho]

/-- ψ(x) = f(x³,x⁶) + x ψ(x⁹). -/
lemma b331_psi_dissection (x : ℂ) (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    thetaPsi x = RNotes.ramanujanTheta (x^3) (x^6) + x * thetaPsi (x^9) := by
  have hx9 : ‖x^9‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx (by norm_num)
  obtain ⟨hs, hpsi⟩ := b331_psi_int x hx0 hx
  obtain ⟨-, hpsi9⟩ := b331_psi_int (x^9) (pow_ne_zero 9 hx0) hx9
  have hA : ∑' k : ℤ, x ^ (2*(k*3)*(k*3) + k*3) = ∑' k : ℤ, x ^ (18*k*k - 3*k) := by
    rw [← (Equiv.neg ℤ).tsum_eq (fun k : ℤ => x ^ (18*k*k - 3*k))]
    apply tsum_congr; intro k
    change x ^ (2*(k*3)*(k*3) + k*3) = x ^ (18*(-k)*(-k) - 3*(-k))
    congr 1; ring
  have hB : ∑' k : ℤ, x ^ (2*(k*3+1)*(k*3+1) + (k*3+1)) =
      ∑' k : ℤ, x ^ (18*k*k + 15*k + 3) := by
    apply tsum_congr; intro k; congr 1; ring
  have hC : ∑' k : ℤ, x ^ (2*(k*3+2)*(k*3+2) + (k*3+2)) =
      x * ∑' n : ℤ, (x^9) ^ (2*n*n + n) := by
    rw [← tsum_mul_left, ← negOneEquiv.tsum_eq (fun n : ℤ => x * (x^9) ^ (2*n*n + n))]
    apply tsum_congr; intro k
    change x ^ (2*(k*3+2)*(k*3+2) + (k*3+2)) = x * (x^9) ^ (2*(-k-1)*(-k-1) + (-k-1))
    rw [← zpow_natCast x 9, ← zpow_mul, ← zpow_one_add₀ hx0]
    congr 1; push_cast; ring
  rw [hpsi, hpsi9, b331_f_split x hx0 hx, b331_tsum_split3 _ hs]
  simp only [hA, hB, hC]

/-! ## Product algebra -/

lemma b331_qpi_ne_zero (a q : ℂ) (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    RNotes.qPochhammerInfinity a q ≠ 0 := by
  apply RNotes.qPochhammerInfinity_ne_zero a q hq
  intro n h
  have h1 : a * q^n = 1 := by
    unfold RNotes.qPochhammerFactor at h
    linear_combination -h
  have h2 : ‖a * q^n‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖a‖ * ‖q‖^n ≤ ‖a‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg a)
      _ < 1 := by linarith
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

/-- Euler: `(-q;q)_∞ (q;q²)_∞ = 1`. -/
lemma b331_euler (q : ℂ) (hq : ‖q‖ < 1) :
    RNotes.qPochhammerInfinity (-q) q * RNotes.qPochhammerInfinity q (q^2) = 1 := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h1 := RNotes.qPochhammerInfinity_mul_neg q q hq
  have h2 := RNotes.qPochhammerInfinity_even_odd q q hq
  rw [show q * q = q^2 by ring] at h2
  have hne := b331_qpi_ne_zero (q^2) (q^2) hq2 hq2
  have h3 : RNotes.qPochhammerInfinity (q^2) (q^2) *
      (RNotes.qPochhammerInfinity (-q) q * RNotes.qPochhammerInfinity q (q^2) - 1) = 0 := by
    linear_combination h1 - RNotes.qPochhammerInfinity (-q) q * h2
  linear_combination (mul_eq_zero.mp h3).resolve_left hne

/-- `(a;q)_∞ = (a;q³)_∞ (aq;q³)_∞ (aq²;q³)_∞`. -/
lemma b331_qpi_mod3 (a q : ℂ) (hq : ‖q‖ < 1) :
    RNotes.qPochhammerInfinity a q =
      RNotes.qPochhammerInfinity a (q^3) * RNotes.qPochhammerInfinity (a*q) (q^3) *
        RNotes.qPochhammerInfinity (a*q^2) (q^3) := by
  have hq3 : ‖q^3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hL : Tendsto (fun M : ℕ => ∏ n ∈ Finset.range (3*M), RNotes.qPochhammerFactor a q n)
      atTop (𝓝 (RNotes.qPochhammerInfinity a q)) :=
    (RNotes.qPochhammer_converges a q hq).tendsto_prod_nat.comp
      (tendsto_atTop_atTop.mpr fun b => ⟨b, fun M hM => by omega⟩)
  have hR := ((RNotes.qPochhammer_converges a (q^3) hq3).tendsto_prod_nat.mul
      (RNotes.qPochhammer_converges (a*q) (q^3) hq3).tendsto_prod_nat).mul
      (RNotes.qPochhammer_converges (a*q^2) (q^3) hq3).tendsto_prod_nat
  have e0 : ∀ k : ℕ, RNotes.qPochhammerFactor a q (3*k) =
      RNotes.qPochhammerFactor a (q^3) k := by
    intro k; simp only [RNotes.qPochhammerFactor]; ring
  have e1 : ∀ k : ℕ, RNotes.qPochhammerFactor a q (3*k+1) =
      RNotes.qPochhammerFactor (a*q) (q^3) k := by
    intro k; simp only [RNotes.qPochhammerFactor]; ring
  have e2 : ∀ k : ℕ, RNotes.qPochhammerFactor a q (3*k+2) =
      RNotes.qPochhammerFactor (a*q^2) (q^3) k := by
    intro k; simp only [RNotes.qPochhammerFactor]; ring
  refine tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall fun M => ?_))
  dsimp only
  rw [prod_range_three_mul (RNotes.qPochhammerFactor a q) M]
  simp only [e0, e1, e2]

end RamanujanLostNotebook.PartI


