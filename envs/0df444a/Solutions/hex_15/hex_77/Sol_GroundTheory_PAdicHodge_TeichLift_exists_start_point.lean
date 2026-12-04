-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_start_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:44:18.285457+00:00
-- url     : https://prove2.me/submissions/413a1b81-6b17-4ec8-a99d-19f64bc1d219

import Mathlib
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_33.hex_5e.Def_GroundTheory_PAdicHodge_ConvergesAtOfNormLeSeq
import Theorems.hex_c8.hex_bb.Thm_GroundTheory_PAdicHodge_TeichLift_ptRad_ptElt
import Theorems.hex_21.hex_61.Thm_GroundTheory_PAdicHodge_TeichLift_ptPi_ptElt
import Theorems.hex_5e.hex_50.Thm_GroundTheory_PAdicHodge_TeichLift_convergesAt_of_norm_le_seq
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_85.hex_68.Thm_GroundTheory_PAdicHodge_Laurent_highIndex_mem
import Theorems.hex_a9.hex_3a.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_mem
import Theorems.hex_d9.hex_66.Thm_GroundTheory_PAdicHodge_Laurent_ne_zero_of_mem_domSet
import Theorems.hex_7b.hex_3b.Thm_GroundTheory_PAdicHodge_Laurent_weight_lt_of_highIndex_lt
import Theorems.hex_ab.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_weight_lt_of_lt_lowIndex
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_65.hex_36.Thm_GroundTheory_PAdicHodge_TeichLift_highIdx_eq_approx
import Theorems.hex_03.hex_14.Thm_GroundTheory_PAdicHodge_TeichLift_isPrimOne_ptElt
import Theorems.hex_75.hex_05.Thm_GroundTheory_PAdicHodge_TeichLift_lowIdx_eq_approx
import Theorems.hex_37.hex_12.Thm_GroundTheory_PAdicHodge_TeichLift_norm_finset_sum_le_ultra
import Theorems.hex_06.hex_ca.Thm_GroundTheory_PAdicHodge_TeichLift_norm_ptEval_le
import Theorems.hex_85.hex_56.Thm_GroundTheory_PAdicHodge_TeichLift_norm_sum_sharp_sub_le
import Theorems.hex_17.hex_ad.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_coe
import Theorems.hex_d0.hex_93.Thm_GroundTheory_PAdicHodge_exists_isRoot_forall_norm_pow_mul_le
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable [IsAlgClosed L] {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : T.RobbaExt ρ0} (hx : x ≠ 0) {r : ℝ} (h : 0 < r ∧ r < ρ0)
    (hm : 1 ≤ T.mult x r) :
    ∃ (c : L) (hc0 : c ≠ 0) (hc1 : ‖c‖ < 1) (hrad : T.ptRad (T.ptElt hc1.le) = r),
      ‖T.ptEval (T.isPrimOne_ptElt hc0 hc1) (hrad.trans_le h.2.le) x‖ <
        T.extNorm ρ0 ⟨r, h.1, h.2.le⟩ x := by
  classical
  set rr : Set.Ioc (0 : ℝ) ρ0 := ⟨r, h.1, h.2.le⟩
  set b := T.approx hx h
  have hb : T.extNorm ρ0 rr (x - b) < T.extNorm ρ0 rr x :=
    T.approx_spec hx h rr le_rfl (mid_rad h).2.2.le
  set N := T.extNorm ρ0 rr x with hNdef
  have hNpos : 0 < N := T.extNorm_pos hx rr
  set a : ℤ → L := T.coeffB b with hadef
  have ha : ConvergesAt a r := T.convergesAt_rad ρ0 b rr
  have hgn : Laurent.gaussNorm a r = N := by
    have e1 := T.extNorm_eq_of_lt hb
    rw [extNorm_coe] at e1
    exact e1
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0] at hgn; simp [Laurent.gaussNorm] at hgn; linarith
  set lo := lowIndex a r
  set hi := highIndex a r
  have hlo := T.lowIdx_eq_approx hx h
  have hhi := T.highIdx_eq_approx hx h
  have hmult : T.mult x r = hi - lo := by rw [mult, hlo, hhi]
  have hwlo : ‖a lo‖ * r ^ lo = N := by
    have := lowIndex_mem h.1 ha ha0; simp only [domSet, Set.mem_setOf_eq] at this; rw [this, hgn]
  have hwhi : ‖a hi‖ * r ^ hi = N := by
    have := highIndex_mem h.1 ha ha0; simp only [domSet, Set.mem_setOf_eq] at this; rw [this, hgn]
  have hwle : ∀ n, ‖a n‖ * r ^ n ≤ N := fun n => hgn ▸ ha.le_gaussNorm n
  set m : ℕ := (hi - lo).toNat
  have hm' : (m : ℤ) = hi - lo := Int.toNat_of_nonneg (by omega)
  have hm1 : 1 ≤ m := by omega
  have hhi' : hi = lo + m := by omega

  set P : Polynomial L := ∑ i ∈ Finset.range (m + 1), Polynomial.C (a (lo + i)) * Polynomial.X ^ i
    with hPdef
  have hcoeff : ∀ k, P.coeff k = if k < m + 1 then a (lo + k) else 0 := fun k => by
    rw [hPdef, Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range (m + 1)) k (fun i => a (lo + i))]
    simp [Finset.mem_range]
  have hlo0 : a lo ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_mul] at hwlo; exact hNpos.ne hwlo
  have hhi0 : a hi ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_mul] at hwhi; exact hNpos.ne hwhi
  have hdeg : P.natDegree = m := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_
      (by rw [hcoeff, if_pos (by omega), ← hhi']; exact hhi0)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi' => ?_
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.1 hi'; omega
  have hP0 : P.coeff 0 ≠ 0 := by rw [hcoeff, if_pos (by omega)]; simpa using hlo0
  obtain ⟨c, hroot, hcj⟩ := exists_isRoot_forall_norm_pow_mul_le (by omega : 0 < P.natDegree) hP0
  have hcoeff0 : P.coeff 0 = a lo := by rw [hcoeff, if_pos (by omega)]; simp
  have hrel : ‖a lo‖ = ‖a hi‖ * r ^ m := by
    have e1 : r ^ hi = r ^ lo * r ^ m := by
      rw [hhi', zpow_add₀ h.1.ne', zpow_natCast]
    have := hwlo.trans hwhi.symm
    rw [e1] at this
    have hlp := zpow_pos h.1 lo
    field_simp at this
    nlinarith [this]

  have hcle : ‖c‖ ≤ r := by
    have := hcj m
    rw [hcoeff, if_pos (by omega), ← hhi', hcoeff0, hrel] at this
    have hn : 0 < ‖a hi‖ := norm_pos_iff.2 hhi0
    have : ‖c‖ ^ m ≤ r ^ m := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) h.1.le (by omega)).1 this
  have hcge : r ≤ ‖c‖ := by
    by_contra hlt
    push_neg at hlt
    have hbound : ∀ i ∈ Finset.range m, ‖a (lo + (i + 1)) * c ^ (i + 1)‖ < ‖a lo‖ := by
      intro i _
      rw [norm_mul, norm_pow]
      have hw := hwle (lo + (i + 1))
      rw [← hwlo, zpow_add₀ h.1.ne'] at hw
      have hz : r ^ ((i : ℤ) + 1) = r ^ (i + 1) := by rw [← zpow_natCast]; push_cast; rfl
      rw [hz] at hw
      have hlp := zpow_pos h.1 lo
      have h1 : ‖a (lo + (i + 1))‖ * r ^ (i + 1) ≤ ‖a lo‖ := by
        have : (‖a (lo + (i + 1))‖ * r ^ (i + 1)) * r ^ lo ≤ ‖a lo‖ * r ^ lo := by nlinarith
        exact le_of_mul_le_mul_right this hlp
      have hcpow : ‖c‖ ^ (i + 1) < r ^ (i + 1) :=
        pow_lt_pow_left₀ hlt (norm_nonneg _) (by omega)
      rcases (norm_nonneg (a (lo + (i + 1)))).lt_or_eq with hpos | heq
      · calc ‖a (lo + (i + 1))‖ * ‖c‖ ^ (i + 1) < ‖a (lo + (i + 1))‖ * r ^ (i + 1) :=
              mul_lt_mul_of_pos_left hcpow hpos
          _ ≤ ‖a lo‖ := h1
      · rw [← heq, zero_mul]; exact norm_pos_iff.2 hlo0
    obtain ⟨i0, hi0mem, hi0max⟩ := (Finset.range m).exists_max_image
      (fun i => ‖a (lo + (i + 1)) * c ^ (i + 1)‖) ⟨0, Finset.mem_range.2 (by omega)⟩
    have hrest : ‖∑ i ∈ Finset.range m, a (lo + (i + 1)) * c ^ (i + 1)‖ < ‖a lo‖ :=
      (norm_finset_sum_le_ultra _ _ (norm_nonneg _) fun i hi' => hi0max i hi').trans_lt
        (hbound i0 hi0mem)
    have hPc : P.eval c = a lo + ∑ i ∈ Finset.range m, a (lo + (i + 1)) * c ^ (i + 1) := by
      rw [hPdef, Polynomial.eval_finset_sum, Finset.sum_range_succ']
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        pow_zero, mul_one, Nat.cast_zero, add_zero]
      push_cast
      ring
    have : P.eval c ≠ 0 := by
      rw [hPc]
      intro h0
      have := ultra_norm_sub_eq_left (a := a lo)
        (b := -∑ i ∈ Finset.range m, a (lo + (i + 1)) * c ^ (i + 1)) (by rw [norm_neg]; exact hrest)
      rw [sub_neg_eq_add, h0, norm_zero] at this
      exact hlo0 (norm_eq_zero.1 this.symm)
    exact this hroot
  have hcr : ‖c‖ = r := le_antisymm hcle hcge
  have hc0 : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hcr; exact h.1.ne hcr
  have hc1 : ‖c‖ < 1 := hcr ▸ (h.2.trans ρ0.2.2)
  have hrad : T.ptRad (T.ptElt hc1.le) = r := (T.ptRad_ptElt hc1.le).trans hcr
  refine ⟨c, hc0, hc1, hrad, ?_⟩
  set hξ0 := T.isPrimOne_ptElt hc0 hc1
  set hr0 := hrad.trans_le h.2.le
  have hIoc : T.ptRadIoc hξ0 hr0 = rr := Subtype.ext hrad
  have har : ConvergesAt a (T.ptRad (T.ptElt hc1.le)) := by rw [hrad]; exact ha
  have hvb : T.ptEval hξ0 hr0 ((b : T.Econ ρ0) : T.RobbaExt ρ0) = T.ptEvalSeq hξ0 a := by
    rw [ptEval_coe]; rfl
  have hterm : ∀ n, T.ptTerm hξ0 a n = T.ptSharp hξ0 (c ^ n * a n) := by
    intro n; rw [ptTerm, T.ptPi_ptElt hc0 hc1, map_mul, map_zpow₀]
  set S : Finset ℤ := (Finset.range (m + 1)).image (fun i : ℕ => lo + i)
  have hSmem : ∀ n, n ∈ S ↔ lo ≤ n ∧ n ≤ hi := by
    intro n
    simp only [S, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi', rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨(n - lo).toNat, by omega, by omega⟩
  set ablock : ℤ → L := fun n => if n ∈ S then a n else 0
  set arest : ℤ → L := fun n => if n ∈ S then 0 else a n
  have hcb : ConvergesAt ablock (T.ptRad (T.ptElt hc1.le)) :=
    convergesAt_of_norm_le_seq har (fun n => by simp only [ablock]; split_ifs <;> simp)
      (T.ptRad_pos' hξ0)
  have hcr' : ConvergesAt arest (T.ptRad (T.ptElt hc1.le)) :=
    convergesAt_of_norm_le_seq har (fun n => by simp only [arest]; split_ifs <;> simp)
      (T.ptRad_pos' hξ0)
  have hsplit : T.ptEvalSeq hξ0 a = T.ptEvalSeq hξ0 ablock + T.ptEvalSeq hξ0 arest := by
    rw [ptEvalSeq, ptEvalSeq, ptEvalSeq, ← (T.summable_ptTerm hξ0 hcb).tsum_add
      (T.summable_ptTerm hξ0 hcr')]
    congr 1
    funext n
    simp only [ptTerm, ablock, arest]
    split_ifs <;> simp
  have hblock : T.ptEvalSeq hξ0 ablock =
      ∑ i ∈ Finset.range (m + 1), T.ptSharp hξ0 (c ^ (lo + i) * a (lo + i)) := by
    rw [ptEvalSeq, tsum_eq_sum (s := S) (fun n hn => by simp [ptTerm, ablock, hn]),
      Finset.sum_image (fun i _ j _ hij => by simpa using hij)]
    refine Finset.sum_congr rfl fun i hi' => ?_
    have hin : lo + (i : ℤ) ∈ S := Finset.mem_image_of_mem _ hi'
    simp only [ptTerm, ablock, if_pos hin, T.ptPi_ptElt hc0 hc1, map_mul, map_zpow₀]
  have hsum0 : ∑ i ∈ Finset.range (m + 1), c ^ (lo + i) * a (lo + i) = 0 := by
    have hev : P.eval c = ∑ i ∈ Finset.range (m + 1), a (lo + i) * c ^ i := by
      rw [hPdef, Polynomial.eval_finset_sum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have : ∑ i ∈ Finset.range (m + 1), c ^ (lo + i) * a (lo + i) = c ^ lo * P.eval c := by
      rw [hev, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [zpow_add₀ hc0, zpow_natCast]; ring
    rw [this, hroot.eq_zero, mul_zero]
  have hA : ‖T.ptEvalSeq hξ0 ablock‖ ≤ r * N := by
    rw [hblock]
    have := T.norm_sum_sharp_sub_le hξ0 (Finset.range (m + 1))
      (fun i => c ^ (lo + i) * a (lo + i)) hNpos.le fun i _ => by
        rw [norm_mul, norm_zpow, hcr, mul_comm]; exact hwle _
    rwa [hsum0, map_zero, sub_zero, hrad] at this
  have hB : ‖T.ptEvalSeq hξ0 arest‖ < N := by
    refine (T.norm_ptEvalSeq_le hξ0 hcr').trans_lt ?_
    rw [hrad]
    by_cases h0 : arest = 0
    · rw [h0]; simp [Laurent.gaussNorm]; exact hNpos
    have hcr'' : ConvergesAt arest r := hrad ▸ hcr'
    have hmem := lowIndex_mem h.1 hcr'' h0
    have hne := ne_zero_of_mem_domSet h.1 hcr'' h0 hmem
    simp only [domSet, Set.mem_setOf_eq] at hmem
    rw [← hmem]
    set n1 := lowIndex arest r
    have hn1S : n1 ∉ S := by
      intro hS; apply hne; simp [arest, hS]
    have hn1 : arest n1 = a n1 := by simp [arest, hn1S]
    rw [hn1, ← hgn]
    rw [hSmem] at hn1S
    rcases (not_and_or.1 hn1S) with h1 | h1
    · exact weight_lt_of_lt_lowIndex h.1 ha ha0 (by omega)
    · exact weight_lt_of_highIndex_lt h.1 ha ha0 (by omega)
  have hbval : ‖T.ptEval hξ0 hr0 ((b : T.Econ ρ0) : T.RobbaExt ρ0)‖ < N := by
    rw [hvb, hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hB)
    exact hA.trans_lt (by nlinarith [h.2.trans ρ0.2.2])
  have hxb : ‖T.ptEval hξ0 hr0 (x - ((b : T.Econ ρ0) : T.RobbaExt ρ0))‖ < N := by
    refine (T.norm_ptEval_le hξ0 hr0 _).trans_lt ?_
    rw [hIoc]; exact hb
  have e : x = ((b : T.Econ ρ0) : T.RobbaExt ρ0) + (x - ((b : T.Econ ρ0) : T.RobbaExt ρ0)) := by ring
  rw [e, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hbval hxb)
end GroundTheory.PAdicHodge.TeichLift
