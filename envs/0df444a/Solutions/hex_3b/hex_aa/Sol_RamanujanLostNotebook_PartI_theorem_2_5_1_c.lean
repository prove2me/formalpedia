-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_2_5_1_c
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:35:10.492435+00:00
-- url     : https://prove2.me/submissions/3bca5a43-5e38-42cd-97db-5f2aab61f3b3

import Definitions.hex_df.hex_95.Def_RamanujanLostNotebook_PartI_ch02_ch02S2
import Definitions.hex_59.hex_91.Def_RamanujanLostNotebook_PartI_ch02_ch02T2
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_83.hex_28.Def_RNotes_PartII_Chapter01_Entry_1_7_14
import Definitions.hex_a9.hex_64.Def_RNotes_PartII_Chapter01_Entry_1_7_13
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_3f.hex_5a.Def_RNotes_PartI_Chapter11_Entry_11_3_2_Proof
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_2_5_1_c`

Title: Theta and eta quotient identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Theorem 2.5.1, p. 77.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
private theorem theorem251c_psi_prod (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPsi q =
      RNotes.qPochhammerInfinity (q ^ 2) (q ^ 2) *
        RNotes.qPochhammerInfinity (-q) q := by
  change RNotes.PartI.Chapter12.PF.ramPsi q = _
  change RNotes.PartII.Chapter01.Entry_1_6_6.psi q = _
  exact RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct q hq

private theorem theorem251c_phi_neg_prod (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPhi (-q) =
      RNotes.qPochhammerInfinity q q /
        RNotes.qPochhammerInfinity (-q) q := by
  have hp :=
    RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg_eq_product_quotient q hq
  have he : thetaPhi (-q) =
      RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg q := by
    calc
      thetaPhi (-q) = RNotes.PartI.Chapter11.phi (-q) := by
        unfold thetaPhi RNotes.PartI.Chapter11.phi
        apply tsum_congr
        intro n
        have hn : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
          push_cast
          exact sq_abs n
        rw [← zpow_natCast, hn]
      _ = _ := by
        rw [RNotes.PartI.Chapter11.Entry_11_3_2_Proof.phi_eq_theta]
        rfl
  exact he.trans hp

private theorem theorem251c_disk_pow (q : ℂ) (hq : ‖q‖ < 1)
    (n : ℕ) (hn : n ≠ 0) : ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (z : ℂ) (hz : z.re < 0) :
    let q0 : ℂ := Complex.exp (z);
    let r0 : ℂ := Complex.exp ((z / 5));
    (((r0 ^ 3) * thetaPsi ((q0 ^ 5)))) ≠ 0 ∧
    (thetaPhi ((-Complex.exp ((5 * z))))) ≠ 0 ∧
    (thetaChi ((-Complex.exp ((5 * z))))) ≠ 0 ∧
    ((ch02T2 (z) ^ 3)) ≠ 0 ∧
    (thetaPsi (r0) / ((r0 ^ 3) * thetaPsi ((q0 ^ 5)))) =
      (ch02S2 (z) / (ch02T2 (z) ^ 3)) := by
  dsimp
  let q : ℂ := Complex.exp (z / 5)
  let v : ℂ := Complex.exp (5 * z)
  have hq : ‖q‖ < 1 := by
    dsimp [q]
    rw [Complex.norm_exp]
    apply Real.exp_lt_one_iff.mpr
    rw [show z / 5 = z * (1 / 5 : ℂ) by ring, Complex.mul_re]
    norm_num [Complex.div_re, Complex.div_im]
    linarith
  have hv : ‖v‖ < 1 := by
    dsimp [v]
    rw [Complex.norm_exp]
    apply Real.exp_lt_one_iff.mpr
    rw [Complex.mul_re]
    norm_num
    linarith
  have he : Complex.exp z ^ 5 = v := by
    dsimp [v]
    rw [← Complex.exp_nat_mul]
    norm_num
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have bridge (w : ℂ) (hw : ‖w‖ < 1) :
      thetaChi (-w) ≠ 0 ∧ thetaPsi w ≠ 0 ∧
      thetaPhi (-w) = thetaChi (-w) ^ 3 * thetaPsi w := by
    let P : ℂ → ℂ → ℂ := RNotes.qPochhammerInfinity
    let A : ℂ := P w (w ^ 2)
    let B : ℂ := P (w ^ 2) (w ^ 2)
    have hw2 := theorem251c_disk_pow w hw 2 (by norm_num)
    have hA : A ≠ 0 :=
      RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one w (w ^ 2) hw hw2
    have hB : B ≠ 0 := RNotes.eulerPochhammerInfinity_ne_zero (w ^ 2) hw2
    have ho : P (-w) w = A⁻¹ := by
      have h := RNotes.PartII.Chapter01.Entry_1_7_14.oddProduct_mul_negProduct w hw
      change A * P (-w) w = 1 at h
      exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using h)
    have hc : thetaChi (-w) = A := by
      simp only [thetaChi, neg_neg, neg_sq]
      rfl
    have hp : thetaPsi w = B / A := by
      have hg := theorem251c_psi_prod w hw
      change thetaPsi w = B * P (-w) w at hg
      rw [ho] at hg
      simpa only [div_eq_mul_inv] using hg
    have hf : thetaPhi (-w) = A ^ 2 * B := by
      have h := RNotes.qPochhammerInfinity_even_odd w w hw
      rw [show w * w = w ^ 2 by ring] at h
      change P w w = A * B at h
      have hh := theorem251c_phi_neg_prod w hw
      change thetaPhi (-w) = P w w / P (-w) w at hh
      rw [h, ho] at hh
      calc
        thetaPhi (-w) = (A * B) / A⁻¹ := hh
        _ = A ^ 2 * B := by field_simp [hA] <;> ring
    rw [hc, hp, hf]
    refine ⟨hA, div_ne_zero hB hA, ?_⟩
    field_simp [hA] <;> ring
  obtain ⟨hcq, hpq, hfq⟩ := bridge q hq
  obtain ⟨hcv, hpv, hfv⟩ := bridge v hv
  have hT : ch02T2 z = q * thetaChi (-q) / thetaChi (-v) := rfl
  have hS : ch02S2 z = thetaPhi (-q) / thetaPhi (-v) := rfl
  have hT0 : ch02T2 z ≠ 0 := by
    rw [hT]
    exact div_ne_zero (mul_ne_zero hq0 hcq) hcv
  rw [he]
  refine ⟨mul_ne_zero (pow_ne_zero _ hq0) hpv, ?_, hcv,
    pow_ne_zero _ hT0, ?_⟩
  · change thetaPhi (-v) ≠ 0
    rw [hfv]
    exact mul_ne_zero (pow_ne_zero _ hcv) hpv
  · change thetaPsi q / (q ^ 3 * thetaPsi v) =
      ch02S2 z / ch02T2 z ^ 3
    rw [hS, hT, hfq, hfv]
    field_simp [hq0, hcq, hcv, hpv] <;> ring
