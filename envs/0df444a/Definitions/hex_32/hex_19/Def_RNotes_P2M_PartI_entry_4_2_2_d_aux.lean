-- Prove2me | Definitions.hex_32.hex_19.Def_RNotes_P2M_PartI_entry_4_2_2_d_aux
-- name    : RNotes_P2M_PartI_entry_4_2_2_d_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T02:56:56.084799+00:00
-- url     : https://prove2.me/theorems/32196255-bf50-5826-811f-ad72a3567055
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_4_2_2_d_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_4_2_2_d_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_4_2_2_d_aux of the rnote repository at 4d5ddaa8.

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
# Auxiliary lemmas for `entry_4_2_2_d`

Residue-3 five-section of the partition-type series:
`S_3(r4hC) = (-r4hT 22 53 1 - r4hT 47 28 0) * G_all`, evaluated against
`1/eulerF q` to give `-(Θ₁₉ + q Θ₃₁)/eulerF q`.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19

noncomputable section

/-- The exponent of the residue-3 theta series, first summand. -/
lemma e422d_r4E_47_28 (n : ℤ) : (r4hE 47 28 0 n : ℤ) = (75*n^2 + 19*n) / 2 := by
  have h := r4hE2 47 28 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- The exponent of the residue-3 theta series, second summand. -/
lemma e422d_r4E_53_22 (n : ℤ) : (r4hE 53 22 0 n : ℤ) = (75*n^2 + 31*n) / 2 := by
  have h := r4hE2 53 22 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- The residue-3 section of `r4hT 7 8 0`. -/
theorem e422d_section_T1_3 :
    r4uSectionR 3 (r4hT 7 8 0) = -r4hT 22 53 1 := by
  have h : r4uSectionR 3 (r4hT 7 8 0) = PowerSeries.C (-1:ℂ) * r4hT 22 53 1 := by
    apply r4uSectionR_theta 3 7 8 0 22 53 1 (-1) (-1)
    · intro k
      have h1 := r4uE2 7 8 0 (5*k+(-1))
      have h2 := r4uE2 22 53 1 k
      norm_num at h1 h2
      have hh : (r4uE 7 8 0 (5*k+(-1)):ℤ)=5*(r4uE 22 53 1 k:ℤ)+3 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4uE2 7 8 0 k
      have h2 : (r4uE 7 8 0 k:ℤ)=5*(n:ℤ)+3 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - k = 10*(n:ℤ) + 6 := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - k = 10*(n:ℤ) + 6 := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 4 := by omega
      refine ⟨(k+1)/5, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num <;> ring
  simpa using h

/-- The residue-3 section of `r4hT 2 13 1`. -/
theorem e422d_section_T2_3 :
    r4uSectionR 3 (r4hT 2 13 1) = -r4hT 47 28 0 := by
  have h : r4uSectionR 3 (r4hT 2 13 1) = PowerSeries.C (-1:ℂ) * r4hT 47 28 0 := by
    apply r4uSectionR_theta 3 2 13 1 47 28 0 1 (-1)
    · intro k
      have h1 := r4uE2 2 13 1 (5*k+1)
      have h2 := r4uE2 47 28 0 k
      norm_num at h1 h2
      have hh : (r4uE 2 13 1 (5*k+1):ℤ)=5*(r4uE 47 28 0 k:ℤ)+3 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4uE2 2 13 1 k
      have h2 : (r4uE 2 13 1 k:ℤ)=5*(n:ℤ)+3 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - 11*k + 2 = 10*(n:ℤ) + 6 := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - 11*k + 2 = 10*(n:ℤ) + 6 := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 1 := by omega
      refine ⟨(k-1)/5, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num <;> ring
  simpa using h

/-- The residue-3 five-section of `r4hC`, as theta numerators times the partition series. -/
theorem e422d_sectionR3 :
    r4uSectionR 3 (r4hC ℂ) =
      (-r4hT 22 53 1 + -r4hT 47 28 0) * r4hG ℂ (fun _ => True) := by
  have h := congrArg (r4uSectionR 3) r4hC_times_five
  change r4uSectionR 3 (r4hC ℂ * r4hP ℂ r4hFive) = r4uSectionR 3 (_+_) at h
  rw [r4hP_five_expand, r4uSectionR_mul_expand 3 (by norm_num), r4uSectionR_add,
    e422d_section_T1_3, e422d_section_T2_3] at h
  have hh := congrArg (fun p : PowerSeries ℂ => p * r4hG ℂ (fun _ => True)) h
  change (_ * _)*r4hG ℂ (fun _ => True) = (_+_)*r4hG ℂ (fun _ => True) at hh
  rw [mul_assoc,r4hPG,mul_one] at hh
  simpa using hh

/-- The coefficient of the residue-3 section is `ch04V (5*n+3)`. -/
theorem e422d_sectionR3_coeff (n : ℕ) :
    (r4uSectionR 3 (r4hC ℂ)).coeff n = (ch04V (5*n+3) : ℂ) := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  have hmap : PowerSeries.map f (r4hC ℤ) = r4hC ℂ := by
    simp only [r4hC,map_mul,r4hP_map,r4hG_map]
  simp only [r4uSectionR,PowerSeries.coeff_mk]
  rw [← hmap,PowerSeries.coeff_map]
  simpa only [f, Int.coe_castRingHom] using
    congrArg (fun z : ℤ => (z : ℂ)) (r4hV_coeff (5*n+3)).symm

/-- Termwise identification of the first alternating series with a theta term. -/
lemma e422d_ch04AlternatingTerm_47_28 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 19 0 q n = RNotes.ramanujanThetaTerm (-(q^47)) (-(q^28)) n := by
  have hA : -(q^47) = (-1 : ℂ) * q^47 := by ring
  have hB : -(q^28) = (-1 : ℂ) * q^28 := by ring
  have hexp : ((75*n^2 + 19*n + 0) / 2).toNat =
      47 * RNotes.thetaForwardExponent n + 28 * RNotes.thetaBackwardExponent n := by
    rw [show 47 * RNotes.thetaForwardExponent n + 28 * RNotes.thetaBackwardExponent n =
        r4hE 47 28 0 n by rw [r4hE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + 19*n + 0) / 2 := by
      rw [show 75*n^2 + 19*n + 0 = 75*n^2 + 19*n by ring, ← e422d_r4E_47_28 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + 19*n + 0 = 75*n^2 + 19*n by ring]
    exact (e422d_r4E_47_28 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← r4hsign n, pow_add]
  ring

/-- Termwise identification of the second alternating series with a theta term. -/
lemma e422d_ch04AlternatingTerm_53_22 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 31 0 q n = RNotes.ramanujanThetaTerm (-(q^53)) (-(q^22)) n := by
  have hA : -(q^53) = (-1 : ℂ) * q^53 := by ring
  have hB : -(q^22) = (-1 : ℂ) * q^22 := by ring
  have hexp : ((75*n^2 + 31*n + 0) / 2).toNat =
      53 * RNotes.thetaForwardExponent n + 22 * RNotes.thetaBackwardExponent n := by
    rw [show 53 * RNotes.thetaForwardExponent n + 22 * RNotes.thetaBackwardExponent n =
        r4hE 53 22 0 n by rw [r4hE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + 31*n + 0) / 2 := by
      rw [show 75*n^2 + 31*n + 0 = 75*n^2 + 31*n by ring, ← e422d_r4E_53_22 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + 31*n + 0 = 75*n^2 + 31*n by ring]
    exact (e422d_r4E_53_22 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← r4hsign n, pow_add]
  ring

/-- The product `r4hP` over all residues is Euler's product `qPochInfPS`. -/
theorem e422d_r4P_all_eq_eulerPS :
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
theorem e422d_r4G_all_eq_partition :
    r4hG ℂ (fun _ => True) = partitionGenFun ℂ := by
  have hG : qPochInfPS ℂ * r4hG ℂ (fun _ => True) = 1 := by
    simpa only [e422d_r4P_all_eq_eulerPS] using r4hPG ℂ (fun _ => True)
  have hP := partitionGenFun_mul_qPochInfPS ℂ
  have hmul : qPochInfPS ℂ * r4hG ℂ (fun _ => True) =
      qPochInfPS ℂ * partitionGenFun ℂ := by
    calc
      _ = 1 := hG
      _ = partitionGenFun ℂ * qPochInfPS ℂ := hP.symm
      _ = _ := mul_comm _ _
  exact (isUnit_qPochInfPS ℂ).mul_right_inj.mp hmul

/-- The residue-3 five-section of `r4hC`, as theta numerators times the partition series. -/
theorem e422d_sectionR3_eq :
    r4uSectionR 3 (r4hC ℂ) =
      (-r4hT 22 53 1 + -r4hT 47 28 0) * partitionGenFun ℂ := by
  rw [e422d_sectionR3, e422d_r4G_all_eq_partition]

/-- Negation in the evaluation relation. -/
theorem e422d_r4Eval_neg {p : PowerSeries ℂ} {q z : ℂ}
    (h : r4hEval p q z) : r4hEval (-p) q (-z) := by
  unfold r4hEval at h ⊢
  simpa [neg_mul] using h.neg

end
end RamanujanLostNotebook.PartI


