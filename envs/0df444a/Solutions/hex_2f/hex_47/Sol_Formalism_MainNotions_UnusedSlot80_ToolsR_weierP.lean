-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ToolsR.weierP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:51:42.276083+00:00
-- url     : https://prove2.me/submissions/a3d1e017-bb14-45c2-a8f5-0a8af16d0ff8

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_70.hex_b2.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_mul
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ToolsR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
namespace Formalism.MainNotions.UnusedSlot80.ToolsR
theorem _root_.solution {A : Type} [CommRing A] (p : A) [IsAdicComplete (Ideal.span {p}) A]
    (hpu : ¬ IsUnit p) (N : ℕ) (g h : PowerSeries A) (hg : IsUnit (constantCoeff g)) :
    ∃ (P : Polynomial A) (u : PowerSeries A), IsUnit u ∧ P.Monic ∧ P.natDegree = N ∧
      (∀ k < N, p ∣ P.coeff k) ∧ g * X ^ N + C p * h = (P : PowerSeries A) * u := by
  set I : Ideal A := Ideal.span {p} with hIdef
  set F : PowerSeries A := g * X ^ N + C p * h with hF
  have hI : I ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact hpu
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have hAnt : Nontrivial A := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    exact hpu (isUnit_of_subsingleton p)
  have hpI : Ideal.Quotient.mk I p = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self p)
  have hJ : ∀ x ∈ I, ∀ y : A, IsUnit (x * y + 1) := fun x hx y =>
    Ideal.mem_jacobson_bot.mp (IsAdicComplete.le_jacobson_bot I hx) y
  have hmap : F.map (Ideal.Quotient.mk I) = g.map (Ideal.Quotient.mk I) * X ^ N := by
    simp [hF, map_C, hpI]
  have hg0 : Ideal.Quotient.mk I (constantCoeff g) ≠ 0 := (hg.map _).ne_zero
  have hord : (F.map (Ideal.Quotient.mk I)).order.toNat = N := by
    rw [hmap]
    have hoN : (g.map (Ideal.Quotient.mk I) * X ^ N).order = (N : ℕ∞) := by
      rw [order_eq_nat]
      refine ⟨?_, fun i hi => ?_⟩
      · rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_map, coeff_zero_eq_constantCoeff]
        exact hg0
      · rw [coeff_mul_X_pow', if_neg (by omega)]
    rw [hoN]
    rfl
  have hdiv : F.IsWeierstrassDivisorAt I := by
    unfold IsWeierstrassDivisorAt
    rw [hord]
    have hc : coeff N F = constantCoeff g * (p * (coeff N h * ↑hg.unit⁻¹) + 1) := by
      have e : constantCoeff g * ↑hg.unit⁻¹ = 1 := hg.mul_val_inv
      rw [hF, map_add, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_C_mul,
        coeff_zero_eq_constantCoeff]
      linear_combination (-(p * coeff N h)) * e
    rw [hc]
    exact hg.mul (hJ p (Ideal.mem_span_singleton_self p) _)
  have HD := hdiv.isWeierstrassDivisionAt_div_mod (f := (X : PowerSeries A) ^ N)
  set q := hdiv.div ((X : PowerSeries A) ^ N)
  set r := hdiv.mod ((X : PowerSeries A) ^ N)
  have hdeg : r.degree < (N : WithBot ℕ) := by
    have := HD.degree_lt
    rw [hord] at this
    exact this
  have heq : (X : PowerSeries A) ^ N = F * q + (r : PowerSeries A) := HD.eq_mul_add

  have hq : IsUnit q := by
    have h1 := congrArg (fun x => coeff N (x.map (Ideal.Quotient.mk I))) heq
    simp only [map_add, map_mul, map_pow, map_X, coeff_X_pow_self] at h1
    rw [hmap, ← Polynomial.polynomial_map_coe, Polynomial.coeff_coe,
      Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_degree_lt hdeg, map_zero, add_zero,
      mul_assoc, mul_comm (X ^ N), ← mul_assoc, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
      ← map_mul, coeff_map, coeff_zero_eq_constantCoeff] at h1
    have h1' : Ideal.Quotient.mk I (constantCoeff g * constantCoeff q) = 1 := by
      rw [← map_mul constantCoeff]
      exact h1.symm
    have h2 : constantCoeff g * constantCoeff q - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1', map_one, sub_self]
    have h3 := hJ _ h2 1
    rw [mul_one, sub_add_cancel] at h3
    rw [isUnit_iff_constantCoeff]
    exact isUnit_of_mul_isUnit_right h3
  refine ⟨Polynomial.X ^ N - r, ↑hq.unit⁻¹, Units.isUnit _, ?_, ?_, ?_, ?_⟩
  · exact (Polynomial.monic_X_pow N).sub_of_left (by rwa [Polynomial.degree_X_pow])
  · have hdN : (Polynomial.X ^ N - r).degree = (N : WithBot ℕ) := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
        Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdN
  · intro k hk
    have := HD.coeff_f_sub_r_mem (i := k) (by rw [hord]; exact hk)
    rw [map_sub, coeff_X_pow, if_neg (by omega), zero_sub, Polynomial.coeff_coe] at this
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg (by omega), zero_sub]
    exact Ideal.mem_span_singleton.mp this
  · rw [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X, heq, add_sub_cancel_right,
      mul_assoc, IsUnit.mul_val_inv, mul_one]
end Formalism.MainNotions.UnusedSlot80.ToolsR
