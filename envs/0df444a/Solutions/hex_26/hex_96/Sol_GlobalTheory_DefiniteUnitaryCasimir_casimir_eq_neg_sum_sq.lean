-- Prove2me | solution 1 for GlobalTheory.DefiniteUnitaryCasimir.casimir_eq_neg_sum_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:59:43.763208+00:00
-- url     : https://prove2.me/submissions/527f05cc-39c9-4620-876c-9e46c5e973d4

import Mathlib
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRep
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_d5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticGelfandInvariantEqNegSumSqDefinite
import Theorems.hex_85.hex_4e.Thm_GlobalTheory_DefiniteUnitaryCasimir_exists_linear_extension
import Theorems.hex_bd.hex_ba.Thm_GlobalTheory_DefiniteUnitaryCasimir_casimir_conj
import Theorems.hex_04.hex_63.Thm_GlobalTheory_DefiniteUnitaryCasimir_cj_conj_single
import Theorems.hex_7a.hex_aa.Thm_GlobalTheory_DefiniteUnitaryCasimir_sum_squares
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a9.hex_3b.Thm_GlobalTheory_UnitaryLieComplexification_rePart_mk
import Theorems.hex_64.hex_66.Thm_GlobalTheory_UnitaryLieComplexification_re_add_im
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
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.DefiniteUnitaryCasimir
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.UnitaryLieComplexification
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.DefiniteUnitaryCasimir
theorem _root_.solution : ∀ (n : ℕ) (J B : Matrix (Fin n) (Fin n) ℂ), IsUnit B.det → (J = Bᴴ * B ∨ J = -(Bᴴ * B)) → ∃ X : Fin n × Fin n × Bool → GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.lieU J, Submodule.span ℝ (Set.range X) = ⊤ ∧ ∀ P Q : Fin n → Fin n → GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.lieU J, (∀ a b, (P a b).1 = (1 / 2 : ℂ) • (Matrix.single a b 1 + -(J⁻¹ * (Matrix.single a b (1 : ℂ))ᴴ * J)) ∧ (Q a b).1 = (1 / (2 * Complex.I)) • (Matrix.single a b 1 - -(J⁻¹ * (Matrix.single a b (1 : ℂ))ᴴ * J))) → ∀ (A : Type) [Ring A] [Algebra ℂ A] (ρ : GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.lieU J → A), (∀ Y Z, ρ (Y + Z) = ρ Y + ρ Z) → (∀ (c : ℝ) Y, ρ (c • Y) = (c : ℂ) • ρ Y) → ∑ a, ∑ b, (ρ (P a b) + Complex.I • ρ (Q a b)) * (ρ (P b a) + Complex.I • ρ (Q b a)) = -∑ i, ρ (X i) * ρ (X i) := by
  intro n J B hB h
  have hBH : IsUnit Bᴴ.det := by rw [det_conjTranspose]; exact hB.star
  have hJ : Jᴴ = J := by
    rcases h with rfl | rfl <;> simp
  have hu : IsUnit J.det := by
    rcases h with rfl | rfl
    · rw [det_mul]; exact hBH.mul hB
    · rw [det_neg, det_mul]; exact (isUnit_one.neg.pow _).mul (hBH.mul hB)
  let F : Fin n → Fin n → Matrix (Fin n) (Fin n) ℂ := fun a b => B⁻¹ * single a b 1 * B
  let X : Fin n × Fin n × Bool → lieU J := fun p =>
    if p.2.2 then rePart hJ hu (F p.1 p.2.1) else imPart hJ hu (F p.1 p.2.1)
  refine ⟨X, ?_, ?_⟩
  · rw [eq_top_iff]
    rintro Y -
    let S : Submodule ℝ (lieU J) := Submodule.span ℝ (Set.range X)
    have hS : ∀ Z : Matrix (Fin n) (Fin n) ℂ, Z ∈ Submodule.span ℂ (Set.range fun p : Fin n × Fin n => F p.1 p.2) →
        ∃ U ∈ S, ∃ V ∈ S, Z = U.1 + Complex.I • V.1 := by
      intro Z hZ
      induction hZ using Submodule.span_induction with
      | mem Z hZ =>
        obtain ⟨⟨a, b⟩, rfl⟩ := hZ
        exact ⟨_, Submodule.subset_span ⟨(a, b, true), rfl⟩, _, Submodule.subset_span ⟨(a, b, false), rfl⟩,
          (re_add_im hJ hu _).symm⟩
      | zero => exact ⟨0, S.zero_mem, 0, S.zero_mem, by simp⟩
      | add Z W _ _ hZ hW =>
        obtain ⟨U, hU, V, hV, rfl⟩ := hZ
        obtain ⟨U', hU', V', hV', rfl⟩ := hW
        refine ⟨U + U', S.add_mem hU hU', V + V', S.add_mem hV hV', ?_⟩
        change _ = (U.1 + U'.1) + Complex.I • (V.1 + V'.1)
        module
      | smul c Z _ hZ =>
        obtain ⟨U, hU, V, hV, rfl⟩ := hZ
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        generalize c.re = a at hc
        generalize c.im = b at hc
        subst hc
        refine ⟨a • U - b • V, S.sub_mem (S.smul_mem _ hU) (S.smul_mem _ hV), b • U + a • V,
          S.add_mem (S.smul_mem _ hU) (S.smul_mem _ hV), ?_⟩
        have hII : ∀ (m : Matrix (Fin n) (Fin n) ℂ), Complex.I • Complex.I • m = -m := by
          intro m
          rw [smul_smul, Complex.I_mul_I, neg_one_smul]
        change _ = ((a : ℂ) • U.1 - (b : ℂ) • V.1) + Complex.I • ((b : ℂ) • U.1 + (a : ℂ) • V.1)
        simp only [add_smul, smul_add, mul_smul, hII]
        module
    have hY : Y.1 ∈ Submodule.span ℂ (Set.range fun p : Fin n × Fin n => F p.1 p.2) := by
      have : Y.1 = B⁻¹ * (B * Y.1 * B⁻¹) * B := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hB, Matrix.one_mul, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul B hB, Matrix.mul_one]
      rw [this, Matrix.matrix_eq_sum_single (B * Y.1 * B⁻¹)]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
      have : Matrix.single a b ((B * Y.1 * B⁻¹) a b) = (B * Y.1 * B⁻¹) a b • Matrix.single a b (1 : ℂ) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [this, mul_smul_comm, smul_mul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)
    obtain ⟨U, hU, V, -, hUV⟩ := hS _ hY
    have h1 := rePart_mk hJ hu U V
    have h2 := rePart_mk hJ hu Y 0
    have h3 : Y.1 + Complex.I • (0 : lieU J).1 = Y.1 := by simp
    rw [h3, hUV, h1] at h2
    rw [← h2]
    exact hU
  · intro P Q hPQ A _ _ ρ hadd hsm
    obtain ⟨R, hR, hX⟩ := exists_linear_extension hJ hu ρ hadd hsm
    have hP : ∀ a b, P a b = rePart hJ hu (single a b 1) := fun a b => Subtype.ext (hPQ a b).1
    have hQ : ∀ a b, Q a b = imPart hJ hu (single a b 1) := fun a b => Subtype.ext (hPQ a b).2
    simp only [hP, hQ, ← hR]
    rw [casimir_conj R B hB, sum_squares (fun a b => R (F a b))]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e1 : ρ (X (a, b, true)) = (1 / 2 : ℂ) • (R (F a b) - R (F b a)) := by
      rw [← hX]
      change R ((1 / 2 : ℂ) • (F a b + cj J (F a b))) = _
      rw [cj_conj_single B hB h, map_smul, map_add, map_neg, ← sub_eq_add_neg]
    have e2 : ρ (X (a, b, false)) = (1 / (2 * Complex.I) : ℂ) • (R (F a b) + R (F b a)) := by
      rw [← hX]
      change R ((1 / (2 * Complex.I) : ℂ) • (F a b - cj J (F a b))) = _
      rw [cj_conj_single B hB h, map_smul, map_sub, map_neg, sub_neg_eq_add]
    rw [Fintype.sum_bool, e1, e2]
end GlobalTheory.DefiniteUnitaryCasimir
