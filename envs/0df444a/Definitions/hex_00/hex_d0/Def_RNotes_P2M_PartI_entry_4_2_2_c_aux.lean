-- Prove2me | Definitions.hex_00.hex_d0.Def_RNotes_P2M_PartI_entry_4_2_2_c_aux
-- name    : RNotes_P2M_PartI_entry_4_2_2_c_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T02:56:30.889911+00:00
-- url     : https://prove2.me/theorems/00d0eb50-75f6-5667-afbc-c987d8565c4e
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_4_2_2_c_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_4_2_2_c_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_4_2_2_c_aux of the rnote repository at 4d5ddaa8.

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
# Auxiliary lemmas for `entry_4_2_2_c`

Residue-2 five-section of the partition-type series:
`S_2(r4hC) = (-r4hT 23 52 1 + r4hT 2 73 8) * G_all`, evaluated against
`1/eulerF q` to give `-(q*(Θ₂₃₅₂ - q^7 Θ₂₇₃))/eulerF q`.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19

noncomputable section

/-- The exponent of the residue-2 theta series, first summand. -/
lemma e422c_r4E_52_23 (n : ℤ) : (r4hE 52 23 0 n : ℤ) = (75*n^2 + 29*n) / 2 := by
  have h := r4hE2 52 23 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- The exponent of the residue-2 theta series, second summand. -/
lemma e422c_r4E_73_2 (n : ℤ) : (r4hE 73 2 0 n : ℤ) = (75*n^2 + 71*n) / 2 := by
  have h := r4hE2 73 2 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- The residue-2 section of `r4hT 7 8 0`. -/
theorem e422c_section_T1_2 :
    r4uSectionR 2 (r4hT 7 8 0) = -r4hT 52 23 1 := by
  have h : r4uSectionR 2 (r4hT 7 8 0) = PowerSeries.C (-1:ℂ) * r4hT 52 23 1 := by
    apply r4uSectionR_theta 2 7 8 0 52 23 1 1 (-1)
    · intro k
      have h1 := r4uE2 7 8 0 (5*k+1)
      have h2 := r4uE2 52 23 1 k
      norm_num at h1 h2
      have hh : (r4uE 7 8 0 (5*k+1):ℤ)=5*(r4uE 52 23 1 k:ℤ)+2 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4uE2 7 8 0 k
      have h2 : (r4uE 7 8 0 k:ℤ)=5*(n:ℤ)+2 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - k = 10*(n:ℤ) + 4 := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - k = 10*(n:ℤ) + 4 := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 1 := by omega
      refine ⟨(k-1)/5, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num <;> ring
  simpa using h

/-- The residue-2 section of `r4hT 2 13 1`. -/
theorem e422c_section_T2_2 :
    r4uSectionR 2 (r4hT 2 13 1) = r4hT 2 73 8 := by
  have h : r4uSectionR 2 (r4hT 2 13 1) = PowerSeries.C (1:ℂ) * r4hT 2 73 8 := by
    apply r4uSectionR_theta 2 2 13 1 2 73 8 (-2) 1
    · intro k
      have h1 := r4uE2 2 13 1 (5*k+(-2))
      have h2 := r4uE2 2 73 8 k
      norm_num at h1 h2
      have hh : (r4uE 2 13 1 (5*k+(-2)):ℤ)=5*(r4uE 2 73 8 k:ℤ)+2 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4uE2 2 13 1 k
      have h2 : (r4uE 2 13 1 k:ℤ)=5*(n:ℤ)+2 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - 11*k + 2 = 10*(n:ℤ) + 4 := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - 11*k + 2 = 10*(n:ℤ) + 4 := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 3 := by omega
      refine ⟨(k+2)/5, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num <;> ring
  simpa using h

/-- The residue-2 five-section of `r4hC`, as theta numerators times the partition series. -/
theorem e422c_sectionR2 :
    r4uSectionR 2 (r4hC ℂ) =
      (-r4hT 52 23 1 + r4hT 2 73 8) * r4hG ℂ (fun _ => True) := by
  have h := congrArg (r4uSectionR 2) r4hC_times_five
  change r4uSectionR 2 (r4hC ℂ * r4hP ℂ r4hFive) = r4uSectionR 2 (_+_) at h
  rw [r4hP_five_expand, r4uSectionR_mul_expand 2 (by norm_num), r4uSectionR_add,
    e422c_section_T1_2, e422c_section_T2_2] at h
  have hh := congrArg (fun p : PowerSeries ℂ => p * r4hG ℂ (fun _ => True)) h
  change (_ * _)*r4hG ℂ (fun _ => True) = (_+_)*r4hG ℂ (fun _ => True) at hh
  rw [mul_assoc,r4hPG,mul_one] at hh
  simpa using hh

/-- The coefficient of the residue-2 section is `ch04V (5*n+2)`. -/
theorem e422c_sectionR2_coeff (n : ℕ) :
    (r4uSectionR 2 (r4hC ℂ)).coeff n = (ch04V (5*n+2) : ℂ) := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  have hmap : PowerSeries.map f (r4hC ℤ) = r4hC ℂ := by
    simp only [r4hC,map_mul,r4hP_map,r4hG_map]
  simp only [r4uSectionR,PowerSeries.coeff_mk]
  rw [← hmap,PowerSeries.coeff_map]
  simpa only [f, Int.coe_castRingHom] using
    congrArg (fun z : ℤ => (z : ℂ)) (r4hV_coeff (5*n+2)).symm

/-- Termwise identification of the first alternating series with a theta term. -/
lemma e422c_ch04AlternatingTerm_52_23 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 29 0 q n = RNotes.ramanujanThetaTerm (-(q^52)) (-(q^23)) n := by
  have hA : -(q^52) = (-1 : ℂ) * q^52 := by ring
  have hB : -(q^23) = (-1 : ℂ) * q^23 := by ring
  have hexp : ((75*n^2 + 29*n + 0) / 2).toNat =
      52 * RNotes.thetaForwardExponent n + 23 * RNotes.thetaBackwardExponent n := by
    rw [show 52 * RNotes.thetaForwardExponent n + 23 * RNotes.thetaBackwardExponent n =
        r4hE 52 23 0 n by rw [r4hE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + 29*n + 0) / 2 := by
      rw [show 75*n^2 + 29*n + 0 = 75*n^2 + 29*n by ring, ← e422c_r4E_52_23 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + 29*n + 0 = 75*n^2 + 29*n by ring]
    exact (e422c_r4E_52_23 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← r4hsign n, pow_add]
  ring

/-- Termwise identification of the second alternating series with a theta term. -/
lemma e422c_ch04AlternatingTerm_73_2 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 71 0 q n = RNotes.ramanujanThetaTerm (-(q^73)) (-(q^2)) n := by
  have hA : -(q^73) = (-1 : ℂ) * q^73 := by ring
  have hB : -(q^2) = (-1 : ℂ) * q^2 := by ring
  have hexp : ((75*n^2 + 71*n + 0) / 2).toNat =
      73 * RNotes.thetaForwardExponent n + 2 * RNotes.thetaBackwardExponent n := by
    rw [show 73 * RNotes.thetaForwardExponent n + 2 * RNotes.thetaBackwardExponent n =
        r4hE 73 2 0 n by rw [r4hE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + 71*n + 0) / 2 := by
      rw [show 75*n^2 + 71*n + 0 = 75*n^2 + 71*n by ring, ← e422c_r4E_73_2 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + 71*n + 0 = 75*n^2 + 71*n by ring]
    exact (e422c_r4E_73_2 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← r4hsign n, pow_add]
  ring

/-- The product `r4hP` over all residues is Euler's product `qPochInfPS`. -/
theorem e422c_r4P_all_eq_eulerPS :
    r4hP ℂ (fun _ => True) = qPochInfPS ℂ := by
  apply r4hEval_unique _ _ (fun q => RNotes.eulerFunction q)
  · intro q hq
    simpa only [r4hA_all] using r4hP_eval (fun _ => True) q hq
  · intro q hq
    have h :=
      RNotes.PartIII.Chapter06.Entry_6_3_1_Analytic.hasSum_qPochInfPS q
        (by linarith : ‖q‖ < 1)
    rw [RNotes.Upstream.eulerPentagonalInfiniteProduct_eq_qPochhammer] at h
    simpa only [r4hEval, RNotes.eulerFunction] using h

/-- The reciprocal product `r4hG` over all residues is the partition generating function. -/
theorem e422c_r4G_all_eq_partition :
    r4hG ℂ (fun _ => True) = partitionGenFun ℂ := by
  have hG : qPochInfPS ℂ * r4hG ℂ (fun _ => True) = 1 := by
    simpa only [e422c_r4P_all_eq_eulerPS] using r4hPG ℂ (fun _ => True)
  have hP := partitionGenFun_mul_qPochInfPS ℂ
  have hmul : qPochInfPS ℂ * r4hG ℂ (fun _ => True) =
      qPochInfPS ℂ * partitionGenFun ℂ := by
    calc
      _ = 1 := hG
      _ = partitionGenFun ℂ * qPochInfPS ℂ := hP.symm
      _ = _ := mul_comm _ _
  exact (isUnit_qPochInfPS ℂ).mul_right_inj.mp hmul

/-- The residue-2 five-section of `r4hC`, as theta numerators times the partition series. -/
theorem e422c_sectionR2_eq :
    r4uSectionR 2 (r4hC ℂ) =
      (r4hT 2 73 8 + -r4hT 52 23 1) * partitionGenFun ℂ := by
  rw [e422c_sectionR2, e422c_r4G_all_eq_partition]
  ring

/-- Negation in the evaluation relation. -/
theorem e422c_r4Eval_neg {p : PowerSeries ℂ} {q z : ℂ}
    (h : r4hEval p q z) : r4hEval (-p) q (-z) := by
  unfold r4hEval at h ⊢
  simpa [neg_mul] using h.neg

end
end RamanujanLostNotebook.PartI


