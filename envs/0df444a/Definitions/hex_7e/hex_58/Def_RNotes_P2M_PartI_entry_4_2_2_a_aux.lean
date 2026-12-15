-- Prove2me | Definitions.hex_7e.hex_58.Def_RNotes_P2M_PartI_entry_4_2_2_a_aux
-- name    : RNotes_P2M_PartI_entry_4_2_2_a_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:18:52.478627+00:00
-- url     : https://prove2.me/theorems/7e584a7f-349f-5ac6-8b9e-6a6efe0cb003
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_4_2_2_a_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_4_2_2_a_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 8 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_4_2_2_a_aux of the rnote repository at d8d674d3.

import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Definitions.hex_0b.hex_32.Def_RNotes_P2M_PartI_corollary_4_2_1_h
import Definitions.hex_10.hex_42.Def_RNotes_P2M_PartI_corollary_4_2_2_f
import Definitions.hex_a1.hex_f7.Def_RNotes_P2M_PartI_entry_4_2_2_e
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary lemmas for `entry_4_2_2_a`

Residue-0 five-section of the partition-type series:
`S_0(r4hC) = (r4hT 37 38 0 + r4hT 62 13 4) * G_all`, evaluated against
`1/eulerF q` to give `(Θ_37_38 + q^4 Θ_62_13)/eulerF q`.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19

noncomputable section

/-- The exponent of the residue-0 theta series, first summand. -/
lemma e422a_r4E_38_37 (n : ℤ) : (r4hE 38 37 0 n : ℤ) = (75*n^2 + n) / 2 := by
  have h := r4hE2 38 37 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- The exponent of the residue-0 theta series, second summand. -/
lemma e422a_r4E_62_13 (n : ℤ) : (r4hE 62 13 0 n : ℤ) = (75*n^2 + 49*n) / 2 := by
  have h := r4hE2 62 13 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- Termwise identification of the first alternating series with a theta term. -/
lemma e422a_ch04AlternatingTerm_38_37 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 1 0 q n = RNotes.ramanujanThetaTerm (-(q^38)) (-(q^37)) n := by
  have hA : -(q^38) = (-1 : ℂ) * q^38 := by ring
  have hB : -(q^37) = (-1 : ℂ) * q^37 := by ring
  have hexp : ((75*n^2 + 1*n + 0) / 2).toNat =
      38 * RNotes.thetaForwardExponent n + 37 * RNotes.thetaBackwardExponent n := by
    rw [show 38 * RNotes.thetaForwardExponent n + 37 * RNotes.thetaBackwardExponent n =
        r4hE 38 37 0 n by rw [r4hE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + 1*n + 0) / 2 := by
      rw [show 75*n^2 + 1*n + 0 = 75*n^2 + n by ring, ← e422a_r4E_38_37 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + 1*n + 0 = 75*n^2 + n by ring]
    exact (e422a_r4E_38_37 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← r4hsign n, pow_add]
  ring

/-- Termwise identification of the second alternating series with a theta term. -/
lemma e422a_ch04AlternatingTerm_62_13 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 49 0 q n = RNotes.ramanujanThetaTerm (-(q^62)) (-(q^13)) n := by
  have hA : -(q^62) = (-1 : ℂ) * q^62 := by ring
  have hB : -(q^13) = (-1 : ℂ) * q^13 := by ring
  have hexp : ((75*n^2 + 49*n + 0) / 2).toNat =
      62 * RNotes.thetaForwardExponent n + 13 * RNotes.thetaBackwardExponent n := by
    rw [show 62 * RNotes.thetaForwardExponent n + 13 * RNotes.thetaBackwardExponent n =
        r4hE 62 13 0 n by rw [r4hE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + 49*n + 0) / 2 := by
      rw [show 75*n^2 + 49*n + 0 = 75*n^2 + 49*n by ring, ← e422a_r4E_62_13 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + 49*n + 0 = 75*n^2 + 49*n by ring]
    exact (e422a_r4E_62_13 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← r4hsign n, pow_add]
  ring

/-- The residue-0 section of `r4hT 7 8 0`. -/
theorem e422a_section_T1_0 :
    r4uSectionR 0 (r4hT 7 8 0) = r4hT 37 38 0 := by
  have h : r4uSectionR 0 (r4hT 7 8 0) = PowerSeries.C (1:ℂ) * r4uT 37 38 0 := by
    apply r4uSectionR_theta 0 7 8 0 37 38 0 0 1
    · intro k
      have h1 := r4uE2 7 8 0 (5*k+0)
      have h2 := r4uE2 37 38 0 k
      norm_num at h1 h2
      have hh : (r4uE 7 8 0 (5*k+0):ℤ)=5*(r4uE 37 38 0 k:ℤ)+0 := by
        ring_nf at h1 h2 ⊢
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4uE2 7 8 0 k
      have h2 : (r4uE 7 8 0 k:ℤ)=5*(n:ℤ)+0 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - k = 10*(n:ℤ) := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - k = 10*(n:ℤ) := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 0 := by omega
      refine ⟨k/5, by omega⟩
    · intro k
      rw [add_zero,zpow_mul]
      norm_num
  rw [show r4uT 37 38 0 = r4hT 37 38 0 from rfl] at h
  simpa using h

/-- The residue-0 section of `r4hT 2 13 1`. -/
theorem e422a_section_T2_0 :
    r4uSectionR 0 (r4hT 2 13 1) = r4hT 62 13 4 := by
  have h : r4uSectionR 0 (r4hT 2 13 1) = PowerSeries.C (1:ℂ) * r4uT 62 13 4 := by
    apply r4uSectionR_theta 0 2 13 1 62 13 4 2 1
    · intro k
      have h1 := r4uE2 2 13 1 (5*k+2)
      have h2 := r4uE2 62 13 4 k
      norm_num at h1 h2
      have hh : (r4uE 2 13 1 (5*k+2):ℤ)=5*(r4uE 62 13 4 k:ℤ)+0 := by
        ring_nf at h1 h2 ⊢
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4uE2 2 13 1 k
      have h2 : (r4uE 2 13 1 k:ℤ)=5*(n:ℤ)+0 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - 11*k + 2 = 10*(n:ℤ) := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - 11*k + 2 = 10*(n:ℤ) := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 2 := by omega
      refine ⟨k/5, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num <;> ring
  rw [show r4uT 62 13 4 = r4hT 62 13 4 from rfl] at h
  simpa using h

/-- The residue-0 five-section of `r4hC`, as theta numerators times the partition series. -/
theorem e422a_sectionR0 :
    r4uSectionR 0 (r4hC ℂ) =
      (r4hT 37 38 0 + r4hT 62 13 4) * r4hG ℂ (fun _ => True) := by
  have h := congrArg (r4uSectionR 0) r4hC_times_five
  change r4uSectionR 0 (r4hC ℂ * r4hP ℂ r4hFive) = r4uSectionR 0 (_+_) at h
  rw [r4hP_five_expand, r4uSectionR_mul_expand 0 (by norm_num), r4uSectionR_add,
    e422a_section_T1_0, e422a_section_T2_0] at h
  have hh := congrArg (fun p : PowerSeries ℂ => p * r4hG ℂ (fun _ => True)) h
  change (_ * _)*r4hG ℂ (fun _ => True) = (_+_)*r4hG ℂ (fun _ => True) at hh
  rw [mul_assoc,r4hPG,mul_one] at hh
  simpa using hh

/-- The coefficient of the residue-0 section is `ch04V (5*n+0)`. -/
theorem e422a_sectionR0_coeff (n : ℕ) :
    (r4uSectionR 0 (r4hC ℂ)).coeff n = (ch04V (5*n+0) : ℂ) := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  have hmap : PowerSeries.map f (r4hC ℤ) = r4hC ℂ := by
    simp only [r4hC,map_mul,r4hP_map,r4hG_map]
  simp only [r4uSectionR,PowerSeries.coeff_mk]
  rw [← hmap,PowerSeries.coeff_map]
  simpa only [f, Int.coe_castRingHom] using
    congrArg (fun z : ℤ => (z : ℂ)) (r4hV_coeff (5*n+0)).symm

end
end RamanujanLostNotebook.PartI


