-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.head_types_of_types_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:39:19.796151+00:00
-- url     : https://prove2.me/submissions/47e26173-7bf3-43f8-8b3d-5a97f80a992a

import Definitions.hex_35.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadCorrespondenceOfParts
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Theorems.hex_1b.hex_ff.Thm_Formalism_FourierDecayAlt_P_PBI_inner_map_of_norm
import Theorems.hex_fa.hex_20.Thm_Formalism_FourierDecayAlt_P_PBI_hsInner_comp_left
import Theorems.hex_a5.hex_d5.Thm_Formalism_FourierDecayAlt_P_PBI_hsInner_comp_right
import Theorems.hex_e9.hex_5b.Thm_Formalism_FourierDecayAlt_P_PBI_unipotent_level_zero_eq_one
import Theorems.hex_f8.hex_a0.Thm_Formalism_FourierDecayAlt_P_PBI_corner_matrix_level_zero_eq
import Theorems.hex_52.hex_06.Thm_Formalism_FourierDecayAlt_P_PBI_gram_function_level_zero
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_f8.hex_b8.Thm_Formalism_FourierDecayAlt_P_fibre_orbit_description
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Finset Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped Matrix
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : PBI.HeadTypesAt → PBI.HeadTypes := by
  intro hAt Wp Wq _ _ _ _ _ _ P p F w X μ L st Cb ν'r m₀r hD hdd hF hcut hLev x hx γ₀ hγ hζ hfr
  obtain ⟨hex0, hd0⟩ := hAt Wp Wq P p F w X μ L st Cb ν'r m₀r hD hdd hF hcut hLev x hx γ₀ hγ hζ hfr
  set Bs := p.T.bs P.r with hBs
  have hr0 : P.r - P.r = 0 := Nat.sub_self _
  have hstd : C2.Std P.k (P.r - P.r) Bs.z Bs.z' := ⟨Bs.k_pos, ⟨Bs.z_mem, Bs.T_pos⟩, ⟨Bs.z'_mem, Bs.T'_pos⟩⟩
  have hx2G : x.2 ∈ B.GV P.k (P.r - P.r) := hx.2.1.1
  have hGG : 0 < Complex.normSq (Q.zetaL P.k (P.r - P.r) Bs.z Bs.z' (Fin.last _) x.2) -
      Tz P.k (P.r - P.r) Bs.z * Tz P.k (P.r - P.r) Bs.z' := hx.2.2
  have hGpos : 0 < Gf P.k (P.r - P.r) Bs.z Bs.z' γ₀ := by
    rw [PBI.gram_function_level_zero hr0, hζ]; exact hGG
  have hZ : Zhat P.k (P.r - P.r) Bs.z Bs.z' γ₀ = Zhat P.k (P.r - P.r) Bs.z Bs.z' x.2 :=
    PBI.corner_matrix_level_zero_eq hr0 _ _ _ _ hζ
  obtain ⟨s0, hs0, s0', hs0', hgs⟩ :=
    Formalism.FourierDecayAlt.P.fibre_orbit_description P.k (P.r - P.r) Bs.z Bs.z' hstd γ₀ hγ x.2 hx2G hGpos hZ
  obtain ⟨⟨h1, hh1, m1, hm1, rfl⟩, -⟩ := hs0
  obtain ⟨⟨h2, hh2, m2, hm2, rfl⟩, -⟩ := hs0'
  rw [PBI.unipotent_level_zero_eq_one hr0 m1 hm1, PBI.unipotent_level_zero_eq_one hr0 m2 hm2, Matrix.mul_one, Matrix.mul_one] at hgs
  have hW := Formalism.FourierDecayAlt.P.weyl_subgroup_closed P.k (P.r - P.r) Bs.z
  have hW' := Formalism.FourierDecayAlt.P.weyl_subgroup_closed P.k (P.r - P.r) Bs.z'
  have hsi : h1⁻¹ ∈ UWset P.k (P.r - P.r) Bs.z := hW.inv_mem _ hh1
  have hs'i : h2⁻¹ ∈ UWset P.k (P.r - P.r) Bs.z' := hW'.inv_mem _ hh2
  have hu1 : IsUnit h1.det := hW.unit _ hh1
  have hu2 : IsUnit h2.det := hW'.unit _ hh2
  have hπ1 : ∀ v, Bs.π h1 (Bs.π h1⁻¹ v) = v := by
    intro v
    rw [← ContinuousLinearMap.comp_apply, ← Bs.π_rep.2 _ hh1 _ hsi, Matrix.mul_nonsing_inv _ hu1, Bs.π_rep.1]
    rfl
  have hπ2 : ∀ v, Bs.π h1⁻¹ (Bs.π h1 v) = v := by
    intro v
    rw [← ContinuousLinearMap.comp_apply, ← Bs.π_rep.2 _ hsi _ hh1, Matrix.nonsing_inv_mul _ hu1, Bs.π_rep.1]
    rfl
  have hπ'1 : ∀ v, Bs.π' h2 (Bs.π' h2⁻¹ v) = v := by
    intro v
    rw [← ContinuousLinearMap.comp_apply, ← Bs.π'_rep.2 _ hh2 _ hs'i, Matrix.mul_nonsing_inv _ hu2, Bs.π'_rep.1]
    rfl
  have hx0 : (x.1, γ₀) ∈ Q.DomR (JC.parLev P P.r).k (JC.parLev P P.r).r Bs.z Bs.z' := by
    have hpr : (JC.parLev P P.r).r = 0 := Nat.sub_self P.r
    refine ⟨hx.1, ⟨hγ, fun a _ => absurd a.isLt (by omega)⟩, ?_⟩
    change 0 < Complex.normSq (Q.zetaL P.k (P.r - P.r) Bs.z Bs.z' (Fin.last _) γ₀) -
      Tz P.k (P.r - P.r) Bs.z * Tz P.k (P.r - P.r) Bs.z'
    rw [hζ]; exact hGG
  have heq : ∀ Ψ : Q.RadSp (JC.parLev P P.r).k (JC.parLev P P.r).r Bs.z Bs.z' Bs.π Bs.π',
      (Ψ : Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) x.1 x.2 =
        (Bs.π h1⁻¹).comp (((Ψ : Q.Fn (JC.parLev P P.r).k (JC.parLev P P.r).r (Wq →L[ℂ] Wp)) x.1 γ₀).comp
          (Bs.π' h2)) := by
    intro Ψ
    have := Ψ.2.2.2 (x.1, γ₀) hx0 h1⁻¹ hsi h2 hh2
    rw [hgs]; exact this
  have hidem : ∀ ρ u, p.TP.E ρ (p.TP.E ρ u) = p.TP.E ρ u := fun ρ u => by
    rw [← ContinuousLinearMap.comp_apply, p.TP.idem ρ]
  refine ⟨fun U => (Bs.π h1).comp (U.comp (Bs.π' h2⁻¹)),
    fun ρ => (Bs.π h1⁻¹).comp ((p.TP.E ρ).comp (Bs.π h1)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U V
    rw [PBI.hsInner_comp_left _ (Bs.π_unitary _ hh1), PBI.hsInner_comp_right _ (Bs.π'_unitary _ hs'i)]
  · intro ρ U
    ext v
    simp only [ContinuousLinearMap.comp_apply, hπ1]
  · intro ρ
    ext v
    simp only [ContinuousLinearMap.comp_apply, hπ1, hidem]
  · intro ρ v v'
    simp only [ContinuousLinearMap.comp_apply]
    calc inner ℂ (Bs.π h1⁻¹ (p.TP.E ρ (Bs.π h1 v))) v'
        = inner ℂ (Bs.π h1 (Bs.π h1⁻¹ (p.TP.E ρ (Bs.π h1 v)))) (Bs.π h1 v') :=
          (PBI.inner_map_of_norm _ (Bs.π_unitary _ hh1) _ _).symm
      _ = inner ℂ (p.TP.E ρ (Bs.π h1 v)) (Bs.π h1 v') := by rw [hπ1]
      _ = inner ℂ (Bs.π h1 v) (p.TP.E ρ (Bs.π h1 v')) := p.TP.selfAdj ρ _ _
      _ = inner ℂ (Bs.π h1 v) (Bs.π h1 (Bs.π h1⁻¹ (p.TP.E ρ (Bs.π h1 v')))) := by rw [hπ1]
      _ = inner ℂ v (Bs.π h1⁻¹ (p.TP.E ρ (Bs.π h1 v'))) := PBI.inner_map_of_norm _ (Bs.π_unitary _ hh1) _ _
  · intro y e
    rw [heq (y e)]
    ext v
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, hπ1]
    rw [← map_sum]
    congr 1
    have := congrArg (fun T : Wq →L[ℂ] Wp => T (Bs.π' h2 v)) (hex0 (y e))
    simpa only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply] using this
  · intro h hh y e
    rw [heq (P5.act _ y e), hd0 h hh y e, heq (y e)]
    ext v
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      map_sum, map_smul, hπ1]
  · intro Ψ
    rw [heq Ψ]
    ext v
    simp only [ContinuousLinearMap.comp_apply, hπ1, hπ'1]
end Formalism.FourierDecayAlt.P
