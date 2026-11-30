-- Prove2me | solution 1 for GlobalTheory.Mean4.EqualCoeff.average
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:02:15.445652+00:00
-- url     : https://prove2.me/submissions/081132ec-abfa-444f-9dd9-5a3670ac6d3f

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_1a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualCoeffsOfSymmetric
import Definitions.hex_59.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeRenameInvariant
import Definitions.hex_ba.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShapeChangeOfRelabelling
import Theorems.hex_eb.hex_2d.Thm_GlobalTheory_Mean4_EqualCoeff_rename_linRoot
import Theorems.hex_e5.hex_b9.Thm_GlobalTheory_Mean4_EqualCoeff_ev_comp
import Theorems.hex_29.hex_f2.Thm_GlobalTheory_Mean4_EqualCoeff_linRoot_isHomogeneous
import Theorems.hex_5a.hex_b1.Thm_GlobalTheory_Mean4_EqualCoeff_flagDeg_comp
import Theorems.hex_a3.hex_eb.Thm_GlobalTheory_Mean4_EqualCoeff_ev_invForm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_58.hex_2d.Thm_GlobalTheory_FlagPoly_CoefLe_rename_perm
import Theorems.hex_38.hex_e5.Thm_GlobalTheory_FlagPoly_rename_perm_invForm
import Theorems.hex_6c.hex_49.Thm_GlobalTheory_FlagPoly_sum_inv_smul_const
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.EqualCoeff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.Mean4.EqualCoeff
theorem _root_.solution (j d : ℕ) (G : Subgroup (Equiv.Perm ι)) [MulAction.IsPretransitive G ι]
    (φ hh : Pol ι N →ₗ[ℝ] ℝ) (v k e : ℝ)
    (hφ : ∀ σ ∈ G, ∀ F : Pol ι N, F.IsHomogeneous d → φ (rename (Prod.map σ id) F) = φ F)
    (hhh : ∀ σ ∈ G, ∀ F : Pol ι N, F.IsHomogeneous d → hh (rename (Prod.map σ id) F) = hh F)
    (al be : ι → ℝ) (E : Pol ι N) (hE : E.IsHomogeneous d) (hc : CoefLe E e)
    (h : ∀ u : ι → Fin N → ℝ, φ (linRoot u ^ d) =
      v * (hh (linRoot u ^ d) + k * flagDeg ι N u * ev u (invForm j al be)) + ev u E) :
    ∃ (a b : ℝ) (E' : Pol ι N), E'.IsHomogeneous d ∧ CoefLe E' e ∧ ∀ u : ι → Fin N → ℝ, φ (linRoot u ^ d) =
      v * (hh (linRoot u ^ d) + k * flagDeg ι N u * ev u (invForm j (fun _ => a) (fun _ => b))) + ev u E' := by
  obtain ⟨a, ha⟩ := sum_inv_smul_const (G := G) al
  obtain ⟨b, hb⟩ := sum_inv_smul_const (G := G) be
  set n : ℝ := (Fintype.card G : ℝ) with hn
  have hpos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  refine ⟨a / n, b / n, C n⁻¹ * ∑ g : G, rename (fun x : ι × Fin N => ((g : Equiv.Perm ι) x.1, x.2)) E, ?_, ?_, ?_⟩
  · exact (IsHomogeneous.sum _ _ _ fun g _ => hE.rename_isHomogeneous).C_mul _
  · intro m
    rw [coeff_C_mul, coeff_sum, abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun (g : G) _ => hc.rename_perm (g : Equiv.Perm ι) m).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
  · intro u
    have key : ∀ g : G, φ (linRoot u ^ d) =
        v * (hh (linRoot u ^ d) + k * flagDeg ι N u *
          ev u (invForm j (fun τ => al (g⁻¹ • τ)) (fun τ => be (g⁻¹ • τ)))) +
          ev u (rename (fun x : ι × Fin N => ((g : Equiv.Perm ι) x.1, x.2)) E) := by
      intro g
      have h1 := h (fun τ => u ((g : Equiv.Perm ι) τ))
      have hom : (linRoot (fun τ => u ((g : Equiv.Perm ι) τ)) ^ d).IsHomogeneous d := by
        simpa using (linRoot_isHomogeneous (fun τ => u ((g : Equiv.Perm ι) τ))).pow d
      rw [← hφ g g.2 _ hom, ← hhh g g.2 _ hom, map_pow, rename_linRoot, flagDeg_comp, ev_comp, ev_comp,
        rename_perm_invForm] at h1
      exact h1
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset G)) rfl fun g _ => key g
    have hinv : ∑ g : G, ev u (invForm j (fun τ => al (g⁻¹ • τ)) (fun τ => be (g⁻¹ • τ))) =
        n * ev u (invForm j (fun _ => a / n) (fun _ => b / n)) := by
      simp only [ev_invForm]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ha, hb]
      field_simp
    have hev : ev u (C n⁻¹ * ∑ g : G, rename (fun x : ι × Fin N => ((g : Equiv.Perm ι) x.1, x.2)) E) =
        n⁻¹ * ∑ g : G, ev u (rename (fun x : ι × Fin N => ((g : Equiv.Perm ι) x.1, x.2)) E) := by
      unfold ev
      rw [map_mul, eval_C, map_sum]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hinv,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, ← hn] at hs
    rw [hev]
    refine mul_left_cancel₀ hpos.ne' ?_
    rw [hs, mul_add, mul_add n, mul_inv_cancel_left₀ hpos.ne']
    ring
end GlobalTheory.Mean4.EqualCoeff
