-- Prove2me | solution 1 for GlobalTheory.T.weilRepresentation_split_support_projects_vacuum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:23:15.032137+00:00
-- url     : https://prove2.me/submissions/7b02dafb-2e72-4a73-bd1b-43470a5e0ed2

import Mathlib
import Definitions.hex_6f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationSplitSupportProjectsVacuum
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_2b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationSplitSupportProjectsVacuumStatement
import Definitions.hex_01.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinTensAlgebraMap
import Theorems.hex_fe.hex_e9.Thm_Formalism_BasicNotions_Host_conj_sqrtMinusD
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_45.hex_d9.Thm_GlobalTheory_AdTh_IsONFr_mem_dom
import Theorems.hex_29.hex_d8.Thm_GlobalTheory_AdTh_LatOf_isLatOf_tens
import Theorems.hex_0e.hex_51.Thm_GlobalTheory_AdTh_SplitClass_alg_parts
import Theorems.hex_80.hex_e5.Thm_GlobalTheory_AdTh_SplitClass_colsR_rowsC
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_AdTh_SplitClass_colsR_sub
import Theorems.hex_1e.hex_bf.Thm_GlobalTheory_AdTh_SplitClass_conj_std
import Theorems.hex_79.hex_19.Thm_GlobalTheory_AdTh_SplitClass_epsW_neg
import Theorems.hex_a8.hex_27.Thm_GlobalTheory_AdTh_SplitClass_exists_conj
import Theorems.hex_4f.hex_87.Thm_GlobalTheory_AdTh_SplitClass_exists_detAt
import Theorems.hex_03.hex_74.Thm_GlobalTheory_AdTh_SplitClass_exists_part
import Theorems.hex_33.hex_d5.Thm_GlobalTheory_AdTh_SplitClass_exists_rat_sub_mem
import Theorems.hex_36.hex_7a.Thm_GlobalTheory_AdTh_SplitClass_exists_reps
import Theorems.hex_49.hex_7b.Thm_GlobalTheory_AdTh_SplitClass_finTens_sub
import Theorems.hex_48.hex_b8.Thm_GlobalTheory_AdTh_SplitClass_hLat_split
import Theorems.hex_20.hex_85.Thm_GlobalTheory_AdTh_SplitClass_latO_move
import Theorems.hex_ae.hex_3c.Thm_GlobalTheory_AdTh_SplitClass_mt_inj
import Theorems.hex_4e.hex_94.Thm_GlobalTheory_AdTh_SplitClass_norm_epsW
import Theorems.hex_1e.hex_90.Thm_GlobalTheory_AdTh_SplitClass_om_eq_smul_sum
import Theorems.hex_4a.hex_6a.Thm_GlobalTheory_AdTh_SplitClass_projA_smul
import Theorems.hex_ec.hex_ce.Thm_GlobalTheory_AdTh_SplitClass_projA_vac
import Theorems.hex_58.hex_63.Thm_GlobalTheory_AdTh_SplitClass_proj_step
import Theorems.hex_62.hex_c0.Thm_GlobalTheory_AdTh_SplitClass_reads_smul
import Theorems.hex_66.hex_27.Thm_GlobalTheory_AdTh_SplitClass_reads_sum
import Theorems.hex_35.hex_e9.Thm_GlobalTheory_AdTh_SplitClass_suppAt_iff
import Theorems.hex_84.hex_f9.Thm_GlobalTheory_AdTh_SplitClass_tens_le
import Theorems.hex_f6.hex_50.Thm_GlobalTheory_AdTh_VacLine_hostHalfRoot_add_conj_eq_one
import Theorems.hex_96.hex_8a.Thm_GlobalTheory_AdTh_VacLine_isAA_aMul
import Theorems.hex_56.hex_b1.Thm_GlobalTheory_AdTh_VacLine_isRelTraceOneIdempotentModTwo_hostElement
import Theorems.hex_bc.hex_f9.Thm_GlobalTheory_AdTh_VacProj_mem_vset
import Theorems.hex_0d.hex_24.Thm_GlobalTheory_AdTh_VacProj_projA_gphi_eq_sum
import Theorems.hex_73.hex_3f.Thm_GlobalTheory_AdTh_reads_heisO_finOf
import Theorems.hex_71.hex_bd.Thm_GlobalTheory_AdTh_reads_linear_injective_dom
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_0c.hex_ee.Thm_GlobalTheory_DualFamily_span_eq_top
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_0c.hex_db.Thm_GlobalTheory_FinTranslate_isTheta_sum_heisO_fin
import Theorems.hex_7b.hex_79.Thm_GlobalTheory_FrameCplx_cplx_of_frame
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_ed.hex_fb.Thm_GlobalTheory_IdemModTwo_SplitAt_pl_mul
import Theorems.hex_b7.hex_4c.Thm_GlobalTheory_IdemModTwo_SplitAt_unique
import Theorems.hex_1e.hex_f2.Thm_GlobalTheory_IdemModTwo_cA_tmul
import Theorems.hex_55.hex_0a.Thm_GlobalTheory_IdemModTwo_exists_of_star_eq
import Theorems.hex_16.hex_d9.Thm_GlobalTheory_IdemModTwo_fj_inj
import Theorems.hex_e0.hex_6b.Thm_GlobalTheory_IdemModTwo_isSplitIdem_iff
import Theorems.hex_69.hex_fa.Thm_GlobalTheory_IdemModTwo_pl_mul_pl
import Theorems.hex_da.hex_fa.Thm_GlobalTheory_IdemModTwo_singleV_mul
import Theorems.hex_62.hex_f9.Thm_GlobalTheory_IdemModTwo_singleV_sub
import Theorems.hex_0a.hex_65.Thm_GlobalTheory_IdemModTwo_tmul_mul_cA
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_IdemModTwo_val_two_lt
import Theorems.hex_60.hex_f2.Thm_GlobalTheory_Ker_LatTens_latO_eq_hatA
import Theorems.hex_4b.hex_73.Thm_GlobalTheory_Ker_SignVac_char_sympl_hatA
import Theorems.hex_1c.hex_0a.Thm_GlobalTheory_Ker_SignVac_finTens_mem
import Theorems.hex_12.hex_0d.Thm_GlobalTheory_Ker_SignVac_finW_eq
import Theorems.hex_34.hex_30.Thm_GlobalTheory_Ker_SignVac_one_smul_hatA
import Theorems.hex_79.hex_e1.Thm_GlobalTheory_Ker_SignVac_sg_of_cong
import Theorems.hex_c0.hex_db.Thm_GlobalTheory_Ker_SignVac_sg_two
import Theorems.hex_ce.hex_ba.Thm_GlobalTheory_Ker_SignVac_smul_mem_hatA
import Theorems.hex_bc.hex_a8.Thm_GlobalTheory_Ker_epsW_neg_rows
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_29.hex_54.Thm_GlobalTheory_LatVac_char_sympl_eq_one
import Theorems.hex_03.hex_e4.Thm_GlobalTheory_LatVac_finTens_mem_latO
import Theorems.hex_2e.hex_8f.Thm_GlobalTheory_LatVac_latO_induction
import Theorems.hex_15.hex_f4.Thm_GlobalTheory_LatVac_le_of_two_of_half
import Theorems.hex_23.hex_fd.Thm_GlobalTheory_LatVac_one_eq_sum_singleV_add_two_mul
import Theorems.hex_69.hex_47.Thm_GlobalTheory_LatVac_one_mem_intAf
import Theorems.hex_7a.hex_7d.Thm_GlobalTheory_LatVac_tmul_smul_finTens
import Theorems.hex_1d.hex_36.Thm_GlobalTheory_Member_coe_selfDualLatticeInFrameCoordinates_eq
import Theorems.hex_af.hex_d4.Thm_GlobalTheory_MovedLat_hLat_one
import Theorems.hex_c6.hex_60.Thm_GlobalTheory_MovedLat_isSelfDualC_hLat
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_13.hex_30.Thm_GlobalTheory_PlaceModelSum_isOrthSum_of_isIdemSum
import Theorems.hex_81.hex_2a.Thm_GlobalTheory_SW_TensLat_epsW_semichar
import Theorems.hex_38.hex_a3.Thm_GlobalTheory_SW_TensLat_smul_mem_tens
import Theorems.hex_27.hex_94.Thm_GlobalTheory_SW_TensLat_span_of_selfD
import Theorems.hex_5e.hex_a7.Thm_GlobalTheory_SW_TensLat_tens_selfDual
import Theorems.hex_52.hex_db.Thm_GlobalTheory_SW_TensLat_tens_selfDual_semichar_index
import Theorems.hex_73.hex_4e.Thm_GlobalTheory_SW_TensVac_Good_overlap
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_SW_TensVac_heisG_smul
import Theorems.hex_4e.hex_e5.Thm_GlobalTheory_SW_TensVac_ip_smul_left
import Theorems.hex_b9.hex_66.Thm_GlobalTheory_SW_TensVac_rho_sb
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_b8.hex_64.Thm_GlobalTheory_SW_TensVac_vacua
import Theorems.hex_68.hex_da.Thm_GlobalTheory_SW_heisG_laws
import Theorems.hex_48.hex_e1.Thm_GlobalTheory_SplitIdem_exists_split_idempotent
import Theorems.hex_9c.hex_18.Thm_GlobalTheory_SplitIdem_singleV_mem_intAf
import Theorems.hex_fa.hex_31.Thm_GlobalTheory_SplitIdem_star_eq_conj
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_c4.hex_f8.Thm_GlobalTheory_SplitScalar_symplOH_add_self
import Theorems.hex_0e.hex_df.Thm_GlobalTheory_T_adelicZakTheta_exists_unique
import Theorems.hex_90.hex_dc.Thm_GlobalTheory_T_completedTensorLattice_strongApprox_open_compact
import Theorems.hex_d0.hex_49.Thm_GlobalTheory_T_exists_testFunction_of_fockVacuum_thetaFunction
import Theorems.hex_17.hex_f1.Thm_GlobalTheory_T_orthonormal_frame_reading_eq_conjugate_datum_theta
import Theorems.hex_03.hex_d2.Thm_GlobalTheory_T_symplecticCharacter_real_finite_points_match
import Theorems.hex_51.hex_fd.Thm_GlobalTheory_T_thetaKernel_orthonormalFrame_inDomain_periodLinear
import Theorems.hex_20.hex_53.Thm_GlobalTheory_T_thetaKernel_testFunction_map_linear_injective_equivariant
import Theorems.hex_f3.hex_4a.Thm_GlobalTheory_VacSign_isFinOf_iff
import Theorems.hex_52.hex_ce.Thm_GlobalTheory_VacSign_sgnW_half
import Theorems.hex_16.hex_ff.Thm_GlobalTheory_VacSign_sgnW_rat
import Theorems.hex_2f.hex_da.Thm_GlobalTheory_VacSign_sgnW_two
import Theorems.hex_98.hex_36.Thm_GlobalTheory_VacSign_sgn_of_rat
import Theorems.hex_b4.hex_40.Thm_GlobalTheory_VacSign_smul_mem_latO
import Theorems.hex_71.hex_1b.Thm_GlobalTheory_WeilVacMove_isVacO_om
import Theorems.hex_0b.hex_87.Thm_P2M_GlobalTheory_IdemModTwo_SplitAt_one_mul__38c5e94293ed
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdTh
theorem reads_linear_injective : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (r g : ℕ) (hr : W.rank = r) (X : Data D.host.E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r), IsStdChar D ψ (-1) → IsInfFam θ → V.gram = 1 → Even V.rank → IsMod W hr X → IsSympl X bas → ∀ x : Frame X.Ψ r, IsONFr X x → ∀ (f f' : WO V W → ℂ) (φ φ' : TF V.rank g), Reads θ V W hr X bas idx f φ x → Reads θ V W hr X bas idx f' φ' x → (∀ a b : ℂ, Reads θ V W hr X bas idx (a • f + b • f') (a • φ + b • φ') x) ∧ (f = f' → φ = φ') ∧ (IsThetaFunO ψ V W f → IsThetaFunO ψ V W f' → φ = φ' → f = f') := by
  intro D ψ θ V W r g hr X bas idx hψ hθ hV hev hM hS x hx
  exact reads_linear_injective_dom D ψ θ V W r g hr X bas idx hψ hθ hV hev hM hS x hx.mem_dom
end GlobalTheory.AdTh
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.IdemModTwo
open GlobalTheory.SplitIdem
variable (D : D7)
variable {D}
theorem fj_mul_tmul (β α : Af D.host.F) (x : D.host.E) :
    fj D β * pairA D.host.F 0 α ⊗ₜ[D.host.F] x = pairA D.host.F 0 (β * α) ⊗ₜ[D.host.F] x := by
  show (_ ⊗ₜ _) * _ = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  congr 1
  exact Prod.ext (mul_zero _) rfl
end GlobalTheory.IdemModTwo
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.IdemModTwo
open GlobalTheory.SplitIdem
variable (D : D7)
variable {D}
theorem fj_mul_mem {β : Af D.host.F} (hβ : β ∈ intAf D.host.F) {z : Formalism.L2.Theta.AE D} (hz : z ∈ intL D) :
    fj D β * z ∈ intL D := by
  induction hz using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨α, hα, o, rfl⟩ := hw
    refine AddSubgroup.subset_closure ⟨β * α, fun v => ?_, o, fj_mul_tmul β α _⟩
    rw [map_mul]
    exact mul_mem (hβ v) (hα v)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | neg x _ hx => rw [mul_neg]; exact neg_mem hx
end GlobalTheory.IdemModTwo
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.IdemModTwo
open GlobalTheory.SplitIdem
variable (D : D7)
variable {D}
theorem exists_local (W : Formalism.L2.Theta.AE D) (h1 : W + cA D W = fj D 1) (t : D.host.F) (ht : IsIntegral ℤ t)
    (h2 : W * cA D W = fj D (algebraMap D.host.F (Af D.host.F) (2 * t)))
    (v : HeightOneSpectrum (𝓞 D.host.F)) (hv : (2 : 𝓞 D.host.F) ∈ v.asIdeal) :
    ∃ e, SplitAt D v e ∧ ∃ a ∈ intL D, pl D v * W - e = 2 * a := by
  obtain ⟨e, he1, he2, he3, -⟩ := exists_split_idempotent D v hv
  have he : SplitAt D v e := ⟨he1, he2, he3⟩
  obtain ⟨a, ha, h⟩ := he.decomp W (by rw [h1, ← map_mul, mul_one]) _ (by rw [h2, mul_comm])
  obtain ⟨⟨g, hg⟩, hga⟩ := val_two_lt D.host.F v hv t ht a ha
  have hgi : singleV D.host.F v g ∈ intAf D.host.F := singleV_mem_intAf D.host.F v ⟨g, hg⟩
  have h2g : fj D (singleV D.host.F v (2 * g)) = 2 * fj D (singleV D.host.F v g) := by
    rw [← map_ofNat (evalV D.host.F v) 2, ← singleV_mul, two_mul, two_mul, map_add]
  have h1g : fj D (singleV D.host.F v (1 - 2 * g)) = pl D v - 2 * fj D (singleV D.host.F v g) := by
    rw [singleV_sub, map_sub, h2g]
  rcases hga with rfl | hga
  · refine ⟨cA D e, he.conj, _, fj_mul_mem hgi (sub_mem he.mem he.conj.mem), ?_⟩
    linear_combination h + e * h2g + cA D e * h1g + he.conj.pl_mul
  · obtain rfl : a = 1 - 2 * g := by rw [← hga]; ring
    refine ⟨e, he, _, fj_mul_mem hgi (sub_mem he.conj.mem he.mem), ?_⟩
    rw [sub_sub_cancel] at h
    linear_combination h + cA D e * h2g + e * h1g + he.pl_mul
end GlobalTheory.IdemModTwo
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.LatVac
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SplitIdem
section Local
variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
end Local
end GlobalTheory.SplitIdem
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.LatVac
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SplitIdem
section Local
variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
end Local
end GlobalTheory.SplitIdem
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.IdemModTwo
open GlobalTheory.SplitIdem
variable (D : D7)
variable {D}
set_option maxHeartbeats 800000
theorem exists_global (W : Formalism.L2.Theta.AE D) (hW : W ∈ intL D) (h3 : fj D 1 * W = W) (h1 : W + cA D W = fj D 1)
    (t : D.host.F) (ht : IsIntegral ℤ t) (h2 : W * cA D W = fj D (algebraMap D.host.F (Af D.host.F) (2 * t))) :
    ∃ s : Finset (Formalism.L2.Theta.AE D),
      (∀ e ∈ s, IsSplitIdem D e ∧ ∀ e' ∈ s, e ≠ e' → e * e' = 0 ∧ e * cA D e' = 0) ∧
      (∃ a ∈ intL D, W - ∑ e ∈ s, e = 2 * a) ∧ (∃ a ∈ intL D, fj D 1 - ∑ e ∈ s, (e + cA D e) = 2 * a) ∧
      ∀ e, IsSplitIdem D e → e ∈ intL D ∧ (e ∈ s ∨ cA D e ∈ s ∨ ∃ a ∈ intL D, e = 2 * a) := by
  obtain ⟨P, hP, -, β, hβ, hone⟩ := GlobalTheory.LatVac.one_eq_sum_singleV_add_two_mul D.host.F
  have hloc : ∀ v, ∃ e : Formalism.L2.Theta.AE D, ∃ a : Formalism.L2.Theta.AE D, v ∈ P → SplitAt D v e ∧ a ∈ intL D ∧
      pl D v * W - e = 2 * a := fun v => by
    by_cases hv : v ∈ P
    · obtain ⟨e, he, a, ha, h⟩ := exists_local W h1 t ht h2 v (hP v hv)
      exact ⟨e, a, fun _ => ⟨he, ha, h⟩⟩
    · exact ⟨0, 0, fun h => absurd h hv⟩
  choose f g hfg using hloc
  have hinj : ∀ v ∈ P, ∀ v' ∈ P, f v = f v' → v = v' := fun v hv v' hv' h => by
    by_contra hne
    have h3 : pl D v = pl D v' := by rw [← (hfg v hv).1.2.2, ← (hfg v' hv').1.2.2, h]
    have h4 := congrArg (evalV D.host.F v) (fj_inj D h3)
    rw [evalV_singleV_same, evalV_singleV_ne _ v' _ hne] at h4
    exact one_ne_zero h4
  have hone' : fj D 1 = ∑ v ∈ P, pl D v + 2 * fj D β := by
    rw [hone, map_add, map_sum, two_mul, two_mul, map_add]
  have h1L : fj D 1 ∈ intL D :=
    AddSubgroup.subset_closure ⟨1, fun v => by rw [map_one]; exact one_mem _, 1, rfl⟩
  refine ⟨P.image f, fun e he => ?_, ⟨∑ v ∈ P, g v + fj D β * W,
    add_mem (sum_mem fun v hv => (hfg v hv).2.1) (fj_mul_mem hβ hW), ?_⟩,
    ⟨fj D β * fj D 1, fj_mul_mem hβ h1L, ?_⟩, fun e he => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
    refine ⟨(isSplitIdem_iff _).2 ⟨v, (hfg v hv).1⟩, fun e' he' hne => ?_⟩
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 he'
    have hvv : v ≠ v' := fun h => hne (by rw [h])
    exact ⟨(hfg v hv).1.orth (hfg v' hv').1 hvv, (hfg v hv).1.orth (hfg v' hv').1.conj hvv⟩
  · have h4 : ∑ v ∈ P, (pl D v * W - f v) = ∑ v ∈ P, 2 * g v :=
      Finset.sum_congr rfl fun v hv => (hfg v hv).2.2
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h4
    rw [Finset.sum_image hinj]
    linear_combination h4 - h3 + W * hone'
  · rw [Finset.sum_image hinj, Finset.sum_congr rfl fun v hv => (hfg v hv).1.2.2, ← map_mul, mul_one]
    exact sub_eq_of_eq_add' hone'
  · obtain ⟨v, hv⟩ := (isSplitIdem_iff _).1 he
    refine ⟨hv.mem, ?_⟩
    by_cases hvP : v ∈ P
    · rcases (hfg v hvP).1.unique hv with h | h
      · exact Or.inl (Finset.mem_image.2 ⟨v, hvP, h.symm⟩)
      · exact Or.inr (Or.inl (Finset.mem_image.2 ⟨v, hvP, h.symm⟩))
    · refine Or.inr (Or.inr ⟨fj D β * e, fj_mul_mem hβ hv.mem, ?_⟩)
      have h5 : ∑ v' ∈ P, pl D v' * e = 0 := Finset.sum_eq_zero fun v' hv' => by
        have hne : v' ≠ v := fun h => hvP (by rw [← h]; exact hv')
        linear_combination e * pl_mul_pl (D := D) hne - pl D v' * hv.pl_mul
      rw [← Finset.sum_mul] at h5
      linear_combination h5 - hv.one_mul' + e * hone'
end GlobalTheory.IdemModTwo
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.IdemModTwo
open GlobalTheory.SplitIdem
variable (D : D7)
variable {D}
theorem exists_split_idempotents : ∀ (D : D7) (w : D.host.E), IsIntegral ℤ w → w + cc w = 1 → IdemTwo w → ∃ s : Finset (Formalism.L2.Theta.AE D), (∀ e ∈ s, IsSplitIdem D e ∧ ∀ e' ∈ s, e ≠ e' → e * e' = 0 ∧ e * cA D e' = 0) ∧ (∃ a ∈ AddSubgroup.closure {z : Formalism.L2.Theta.AE D | ∃ α ∈ intAf D.host.F, ∃ o : 𝓞 D.host.E, z = pairA D.host.F 0 α ⊗ₜ[D.host.F] (o : D.host.E)}, pairA D.host.F 0 1 ⊗ₜ[D.host.F] w - ∑ e ∈ s, e = 2 * a) ∧ (∃ a ∈ AddSubgroup.closure {z : Formalism.L2.Theta.AE D | ∃ α ∈ intAf D.host.F, ∃ o : 𝓞 D.host.E, z = pairA D.host.F 0 α ⊗ₜ[D.host.F] (o : D.host.E)}, pairA D.host.F 0 1 ⊗ₜ[D.host.F] (1 : D.host.E) - ∑ e ∈ s, (e + cA D e) = 2 * a) ∧ ∀ e, IsSplitIdem D e → e ∈ AddSubgroup.closure {z : Formalism.L2.Theta.AE D | ∃ α ∈ intAf D.host.F, ∃ o : 𝓞 D.host.E, z = pairA D.host.F 0 α ⊗ₜ[D.host.F] (o : D.host.E)} ∧ (e ∈ s ∨ cA D e ∈ s ∨ ∃ a ∈ AddSubgroup.closure {z : Formalism.L2.Theta.AE D | ∃ α ∈ intAf D.host.F, ∃ o : 𝓞 D.host.E, z = pairA D.host.F 0 α ⊗ₜ[D.host.F] (o : D.host.E)}, e = 2 * a) := by
  intro D w hw h1 ⟨b, hb, h2⟩
  change w + star w = 1 at h1
  change w * star w = 2 * b at h2
  have hsb : star b = b := by
    have h3 := congrArg star h2
    rw [star_mul', star_star, mul_comm, h2, star_mul', star_ofNat] at h3
    exact (mul_left_cancel₀ two_ne_zero h3).symm
  obtain ⟨t, rfl⟩ := exists_of_star_eq D hsb
  have ht : IsIntegral ℤ t := (isIntegral_algebraMap_iff (algebraMap D.host.F D.host.E).injective).1 hb
  exact exists_global (pairA D.host.F 0 1 ⊗ₜ[D.host.F] w)
    (AddSubgroup.subset_closure ⟨1, fun v => by rw [map_one]; exact one_mem _, ⟨w, hw⟩, rfl⟩)
    ((fj_mul_tmul (D := D) 1 1 w).trans (by rw [mul_one]))
    (by rw [cA_tmul, ← TensorProduct.tmul_add, h1]; rfl) t ht
    (tmul_mul_cA w (2 * t) (by rw [h2, RingHom.map_mul, map_ofNat]))
end GlobalTheory.IdemModTwo
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_splitIdempotents_of_relTraceOneModTwo : ∀ (D : D7) (w : D.host.E), IsIntegral ℤ w → w + cc w = 1 → IdemTwo w → ∃ s : Finset (Formalism.L2.Theta.AE D), (∀ e ∈ s, IsSplitIdem D e ∧ ∀ e' ∈ s, e ≠ e' → e * e' = 0 ∧ e * cA D e' = 0) ∧ (∃ a ∈ AddSubgroup.closure {z : Formalism.L2.Theta.AE D | ∃ α ∈ intAf D.host.F, ∃ o : 𝓞 D.host.E, z = pairA D.host.F 0 α ⊗ₜ[D.host.F] (o : D.host.E)}, pairA D.host.F 0 1 ⊗ₜ[D.host.F] w - ∑ e ∈ s, e = 2 * a) ∧ (∃ a ∈ AddSubgroup.closure {z : Formalism.L2.Theta.AE D | ∃ α ∈ intAf D.host.F, ∃ o : 𝓞 D.host.E, z = pairA D.host.F 0 α ⊗ₜ[D.host.F] (o : D.host.E)}, pairA D.host.F 0 1 ⊗ₜ[D.host.F] (1 : D.host.E) - ∑ e ∈ s, (e + cA D e) = 2 * a) ∧ ∀ e, IsSplitIdem D e → e ∈ AddSubgroup.closure {z : Formalism.L2.Theta.AE D | ∃ α ∈ intAf D.host.F, ∃ o : 𝓞 D.host.E, z = pairA D.host.F 0 α ⊗ₜ[D.host.F] (o : D.host.E)} ∧ (e ∈ s ∨ cA D e ∈ s ∨ ∃ a ∈ AddSubgroup.closure {z : Formalism.L2.Theta.AE D | ∃ α ∈ intAf D.host.F, ∃ o : 𝓞 D.host.E, z = pairA D.host.F 0 α ⊗ₜ[D.host.F] (o : D.host.E)}, e = 2 * a) := by
  first | exact @GlobalTheory.IdemModTwo.exists_split_idempotents | exact GlobalTheory.IdemModTwo.exists_split_idempotents | (intros; apply GlobalTheory.IdemModTwo.exists_split_idempotents <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Ker.SignVac
open GlobalTheory.LatVac GlobalTheory.SplitScalar
variable {D : D7} {S T : HSp D}
variable {A : AddSubgroup (Matrix (Fin S.rank) (Fin T.rank) D.host.E)}
set_option maxHeartbeats 1000000
theorem isLatVac_iff : ∀ (D : D7) (S T : HSp D) (C : Ctx S T), ∀ w : D.host.E, IsIntegral ℤ w → w + cc w = 1 → IdemTwo w → ∀ (M : ℕ), ∀ Λ ∈ Vset D.host.E S.rank M, ∀ L : Lt D.host.E T.rank, SelfD C.X L → ∀ f, C.IsTh f → (IsLatVac (heisO C.ψ S T) (hatA S T (tens Λ L)) f ↔ ∀ y ∈ tens Λ L, epsW C.X w y • C.rho (finW S T y) f = f) := by
  intro D S T C w hw hw1 hw2 M Λ hΛ L hL f hf
  have hA : ∀ o : 𝓞 D.host.E, ∀ y ∈ tens Λ L, (o : D.host.E) • y ∈ tens Λ L := fun o y hy =>
    TensLat.smul_mem_tens hΛ o.isIntegral_coe hy
  have hfin := (GlobalTheory.T.symplecticCharacter_real_finite_points_match D S T C).2.2.1
  have hH : ∀ u ∈ hatA S T (tens Λ L), ∀ u' ∈ hatA S T (tens Λ L), C.ψ (symplO S T u u') = 1 := by
    refine fun u hu u' hu' => char_sympl_hatA C.std.1.1 hA (fun y hy y' hy' => ?_) hu hu'
    obtain ⟨k, hk⟩ := (TensLat.tens_selfDual hΛ hL y).1 hy y' hy'
    rw [← symplOH_add_self, AddChar.map_add_eq_mul, hfin, hk, ← Complex.exp_add,
      ← Complex.exp_int_mul_two_pi_mul_I (-k)]
    congr 1
    push_cast
    ring
  set ω : Formalism.L2.Theta.AE D := pairA D.host.F 0 1 ⊗ₜ[D.host.F] w with hωdef
  have hωi : ω ∈ intAE D := AddSubgroup.subset_closure ⟨1, one_mem_intAf _, ⟨w, hw⟩, rfl⟩
  have hω : ∀ u ∈ hatA S T (tens Λ L), ω • u ∈ hatA S T (tens Λ L) := fun u hu => smul_mem_hatA hA hωi hu
  have hω' : ∀ u ∈ hatA S T (tens Λ L), ω • u + cA D ω • u = u := by
    intro u hu
    have : cA D ω = pairA D.host.F 0 1 ⊗ₜ[D.host.F] cc w := rfl
    rw [← add_smul, this, hωdef, ← TensorProduct.tmul_add, hw1, one_smul_hatA hu]
  have heps : ∀ y ∈ tens Λ L, sg C.ψ ω (finW S T y) = epsW C.X w y := by
    intro y hy
    have h1 : ω • finW S T y = finW S T (w • y) := by
      rw [finW_eq, finW_eq, hωdef, tmul_smul_finTens, one_mul, Matrix.transpose_smul]
    have h2 := (TensLat.epsW_semichar hΛ hL hw hw1 hy).1
    rw [sg, h1, hfin, Complex.exp_neg]
    exact (eq_inv_of_mul_eq_one_left ((sq _).symm.trans h2)).symm
  obtain ⟨s, hs, ⟨a, ha, hwa⟩, ⟨b, hb, h1b⟩, hall⟩ := GlobalTheory.T.exists_splitIdempotents_of_relTraceOneModTwo D w hw hw1 hw2
  have hhalf : ∀ e, IsSplitIdem D e → ∀ u ∈ hatA S T (tens Λ L), IsHalf e u → sg C.ψ ω u = 1 := by
    intro e he u hu hh
    have heu := (isHalf_iff _ _).1 hh
    have hωu : ω • u = (∑ e' ∈ s, e' * e) • u + 2 • (a • u) := by
      rw [← Finset.sum_mul, mul_smul, heu, hωdef, eq_add_of_sub_eq' hwa, add_smul, two_mul, add_smul, two_nsmul]
    have hau := smul_mem_hatA hA ha hu
    rcases (hall e he).2 with h | h | ⟨c, hc, h⟩
    · refine sg_of_cong hH hu hau (Or.inl ?_)
      rw [hωu, Finset.sum_eq_single_of_mem e h fun e' he' hne => ((hs e' he').2 e h hne).1, he.1, heu]
    · refine sg_of_cong hH hu hau (Or.inr ?_)
      rw [hωu, Finset.sum_eq_zero, zero_smul, zero_add]
      intro e' he'
      by_cases hne : e' = cA D e
      · rw [hne, mul_comm, he.2.1]
      · have := ((hs e' he').2 _ h hne).2
        rwa [GlobalTheory.LatVac.cA_cA] at this
    · rw [← heu, h, two_mul, add_smul, ← two_nsmul]
      exact sg_two hH hω (smul_mem_hatA hA hc hu)
  constructor
  · intro hv y hy
    have hu : finW S T y ∈ hatA S T (tens Λ L) := finTens_mem (one_mem_intAf _) hy
    have hhG : ∀ e, IsSplitIdem D e → e • finW S T y ∈ fixGroup hH hω hω' f := by
      intro e he
      have h1 := smul_mem_hatA hA (hall e he).1 hu
      have h2 : IsHalf e (e • finW S T y) := (isHalf_iff _ _).2 (by rw [smul_smul, he.1])
      exact ⟨h1, by rw [hhalf e he _ h1 h2, hv.2 e he _ h1 h2, one_smul]⟩
    have hbu := smul_mem_hatA hA hb hu
    have hG : finW S T y ∈ fixGroup hH hω hω' f := by
      have hdec : finW S T y = ∑ e ∈ s, (e • finW S T y + cA D e • finW S T y) + 2 • (b • finW S T y) := by
        conv_lhs => rw [← one_smul_hatA hu, eq_add_of_sub_eq' h1b, add_smul, two_mul, add_smul, ← two_nsmul,
          Finset.sum_smul]
        simp only [add_smul]
      rw [hdec]
      refine add_mem (sum_mem fun e he => ?_) ⟨nsmul_mem hbu 2, ?_⟩
      · exact add_mem (hhG e (hs e he).1) (hhG _ (isSplitIdem_conj (hs e he).1))
      · rw [sg_two hH hω hbu, hv.1 _ hbu, one_smul]
    rw [← heps y hy]
    exact hG.2
  · intro hv
    obtain ⟨-, -, hap, hop, -⟩ := GlobalTheory.T.completedTensorLattice_strongApprox_open_compact D S T C Λ L
      ⟨hΛ.1, DualFamily.span_eq_top Λ hΛ.1 fun x => (hΛ.2.1 x).2⟩ ⟨hL.1, TensLat.span_of_selfD C.X hL⟩
    obtain ⟨U, hU, hUf⟩ := hf.level
    obtain ⟨N, hN, hNU⟩ := hop U hU
    have hG : ∀ u ∈ hatA S T (tens Λ L), u ∈ fixGroup hH hω hω' f := by
      intro u hu
      obtain ⟨y, hy, u', hu', rfl⟩ := (hap u hu).2 (2 * N) (by omega)
      refine add_mem ⟨finTens_mem (one_mem_intAf _) hy, ?_⟩ ⟨nsmul_mem hu' _, ?_⟩
      · rw [heps y hy]; exact hv y hy
      · have h1 : (2 * N) • u' ∈ U := by rw [mul_nsmul]; exact hNU _ (nsmul_mem hu' 2)
        rw [hUf _ h1 (hap _ (nsmul_mem hu' _)).1, mul_nsmul', sg_two hH hω (nsmul_mem hu' N), one_smul]
    refine ⟨fun u hu => ?_, fun e he u hu hh => ?_⟩
    · have := (hG _ (nsmul_mem hu 2)).2
      rwa [sg_two hH hω hu, one_smul] at this
    · have := (hG _ hu).2
      rwa [hhalf e he u hu hh, one_smul] at this
end GlobalTheory.Ker.SignVac
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.isLatticeVacuum_iff_signedRational_fixed : ∀ (D : D7) (S T : HSp D) (C : Ctx S T), ∀ w : D.host.E, IsIntegral ℤ w → w + cc w = 1 → IdemTwo w → ∀ (M : ℕ), ∀ Λ ∈ Vset D.host.E S.rank M, ∀ L : Lt D.host.E T.rank, SelfD C.X L → ∀ f, C.IsTh f → (IsLatVac (heisO C.ψ S T) (hatA S T (tens Λ L)) f ↔ ∀ y ∈ tens Λ L, epsW C.X w y • C.rho (finW S T y) f = f) := by
  first | exact @GlobalTheory.Ker.SignVac.isLatVac_iff | exact GlobalTheory.Ker.SignVac.isLatVac_iff | (intros; apply GlobalTheory.Ker.SignVac.isLatVac_iff <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Ker
theorem latVac_th_iff (D : D7) (S T : HSp D) (C : Ctx S T) (w : D.host.E) (hw : IsIntegral ℤ w)
    (h1 : w + cc w = 1) (h2 : IdemTwo w) (M : ℕ) (Λ : Lt D.host.E S.rank) (hΛ : Λ ∈ Vset D.host.E S.rank M)
    (L : Lt D.host.E T.rank) (hL : SelfD C.X L) (x : Frame C.X.Ψ T.rank) (hx : x ∈ C.X.dom)
    (φ : TF S.rank C.g) (hφ : SW.IsSB φ) :
    IsLatVac (heisO C.ψ S T) (hatA S T (tens Λ L)) (C.Th x φ) ↔
      ∀ y ∈ tens Λ L, SW.epsW C.X w y • heisG C.X C.bas y φ = φ := by
  have hth : C.IsTh (C.Th x φ) := (GlobalTheory.T.adelicZakTheta_exists_unique D S T C x hx φ hφ).1.1
  rw [GlobalTheory.T.isLatticeVacuum_iff_signedRational_fixed D S T C w hw h1 h2 M Λ hΛ L hL _ hth]
  have hsb : ∀ y, SW.IsSB (heisG C.X C.bas y φ) := fun y =>
    ((GlobalTheory.SW.heisG_laws D.host.E T.rank C.X C.g C.bas C.idx S.rank C.sympl C.even).2.2.2 y φ hφ).1
  have hrho := (GlobalTheory.T.thetaKernel_testFunction_map_linear_injective_equivariant D S T C x hx φ hφ).2.2.1
  constructor
  · intro h y hy
    have h' := h (-y) (neg_mem hy)
    rw [hrho, neg_neg, epsW_neg_rows] at h'
    have hsb' : SW.IsSB (SW.epsW C.X w y • heisG C.X C.bas y φ) :=
      GlobalTheory.SW.TensVac.rho_sb (idx := C.idx) (hs := C.sympl) (hn := C.even) y hφ
    rw [← (GlobalTheory.T.thetaKernel_testFunction_map_linear_injective_equivariant D S T C x hx _ (hsb y)).2.1] at h'
    exact ((GlobalTheory.T.thetaKernel_testFunction_map_linear_injective_equivariant D S T C x hx _ hsb').1 φ hφ).2 h'
  · intro h y hy
    have h' := h (-y) (neg_mem hy)
    rw [epsW_neg_rows] at h'
    rw [hrho, ← (GlobalTheory.T.thetaKernel_testFunction_map_linear_injective_equivariant D S T C x hx _ (hsb (-y))).2.1, h']
end GlobalTheory.Ker
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Ker
theorem latVac_th_line : ∀ (D : D7) (S T : HSp D) (C : Ctx S T), ∀ w : D.host.E, IsIntegral ℤ w → w + cc w = 1 → IdemTwo w → ∀ (M : ℕ), ∀ Λ ∈ Vset D.host.E S.rank M, ∀ L : Lt D.host.E T.rank, SelfD C.X L → (∀ x ∈ C.X.dom, ∀ φ : TF S.rank C.g, SW.IsSB φ → (IsLatVac (heisO C.ψ S T) (hatA S T (tens Λ L)) (C.Th x φ) ↔ ∀ y ∈ tens Λ L, SW.epsW C.X w y • heisG C.X C.bas y φ = φ)) ∧ ∀ B, C.IsB B → ∀ v, IsVac C.X C.bas w (tens Λ L) v → ∀ f, C.IsTh f → C.IsFock B f → IsLatVac (heisO C.ψ S T) (hatA S T (tens Λ L)) f → ∃ t : ℂ, f = t • (C.Th (C.xB B) v) := by
  intro D S T C w hw h1 h2 M Λ hΛ L hL
  refine ⟨fun x hx φ hφ => latVac_th_iff D S T C w hw h1 h2 M Λ hΛ L hL x hx φ hφ, ?_⟩
  intro B hB v hv f hf hF hlat
  obtain ⟨φ, hφ, rfl⟩ := GlobalTheory.T.exists_testFunction_of_fockVacuum_thetaFunction D S T C B hB f hf hF
  have hx : C.xB B ∈ C.X.dom := ((GlobalTheory.T.thetaKernel_orthonormalFrame_inDomain_periodLinear D S T C).2 B hB).2.1
  have hfix := (latVac_th_iff D S T C w hw h1 h2 M Λ hΛ L hL (C.xB B) hx φ hφ).1 hlat
  have hline := (GlobalTheory.SW.TensVac.vacua D.host.E T.rank C.X C.g C.bas C.idx S.rank C.sympl C.even
    w hw h1 L hL M Λ hΛ).2.1 v φ hv hφ hfix
  refine ⟨SW.ip φ v, ?_⟩
  calc C.Th (C.xB B) φ = C.Th (C.xB B) (SW.ip φ v • v) := by rw [← hline]
    _ = SW.ip φ v • C.Th (C.xB B) v := (GlobalTheory.T.thetaKernel_testFunction_map_linear_injective_equivariant D S T C _ hx v hv.1).2.1 _
end GlobalTheory.Ker
end
section
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdTh.VacLine
theorem vac_reads : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (r g : ℕ) (hr : W.rank = r) (X : Data D.host.E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r), IsStdChar D ψ (-1) → IsInfFam θ → V.gram = 1 → Even V.rank → IsMod W hr X → IsSympl X bas → ∀ (H : Geo.Tor.Host D.host.E), (H.rt : D.host.E) = D.host.sqrtMinusD → ∀ (ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)) (Λ' : Lt D.host.E V.rank) (L : Lt D.host.E r), V.SigOK → W.SigOK → IsSelfDualC V ΛV → IsSelfDualC W ΛW → (∀ v : Fin V.rank → D.host.E, v ∈ Λ' ↔ (fun j => star (v j)) ∈ ΛV) → (∀ L₀ : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E), L₀ = Submodule.span (𝓞 D.host.E) {w | ∃ a : D.host.E, a ∈ D.host.AA ∧ ∃ v ∈ ΛW, w = a • v} → L = latR hr L₀) → ∀ (x : Frame X.Ψ r) (s : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ), IsONFr X x → IsInvOf W hr X x s → ∀ f, IsVacO ψ θ V W (fun _ => 1) s (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) f → ∀ v : TF V.rank g, IsVac X bas (H.w0 : D.host.E) (tens Λ' L) v → ∃ κ : ℂ, κ ≠ 0 ∧ Reads θ V W hr X bas idx f (κ • v) x := by
  intro D ψ θ V W r g hr X bas idx hψ hθ hV he hX hs H _ ΛV ΛW Λ' L _ _ hΛV hΛW hΛ' hL x s hx hsx f hf v hv
  obtain ⟨-, hsd, hU, hfg⟩ := LatOf.isLatOf_tens D ψ θ V W r g hr X bas idx hψ hθ hV he hX hs ΛV ΛW Λ' L hΛV hΛW hΛ' hL
  subst hr
  have hL' : L = LatOf.aMul ΛW := by
    rw [hL (LatOf.aMul ΛW) rfl]
    exact Submodule.map_id _
  subst hL'
  obtain ⟨X', m, hq', hq, bas', idx', hs', -, -, hEF, hh, -, -, hfr⟩ :=
    GlobalTheory.T.orthonormal_frame_reading_eq_conjugate_datum_theta D ψ θ V W g X bas idx hψ hθ he hV hX hs
  obtain ⟨⟨B, hB⟩, hall⟩ := hfr x hx
  obtain ⟨hIB, -, hsB, -, -, -, -, -, hrd⟩ := hall B hB
  set C : GlobalTheory.Ker.Ctx V W := ⟨ψ, hψ, θ, hθ, X', m, g, X.p0, hq', bas', idx', hs', he⟩ with hC
  obtain rfl := hsB s hsx
  have hsd' : SelfD C.X (LatOf.aMul ΛW) := by
    refine ⟨hsd.1, fun u => (hsd.2 u).trans ?_⟩
    change _ ↔ ∀ y ∈ LatOf.aMul ΛW, ∃ k : ℤ, EF X' u y = k
    simp only [hEF]
  have hv' : IsVac C.X C.bas (H.w0 : D.host.E) (tens Λ' (LatOf.aMul ΛW)) v := by
    refine ⟨hv.1, hv.2.1, fun y hy => ?_⟩
    change epsW X' _ y • heisG X' bas' y v = v
    have e : epsW X' (H.w0 : D.host.E) y = epsW X (H.w0 : D.host.E) y := by simp only [epsW, hEF]
    rw [e, hh]
    exact hv.2.2 y hy
  have hlat := hf.2.lat
  rw [GlobalTheory.Ker.LatTens.latO_eq_hatA D V W C ΛV Λ' ΛW _ hΛ' (isAA_aMul ΛW)] at hlat
  obtain ⟨t, ht⟩ := (GlobalTheory.Ker.latVac_th_line D V W C _ H.w0.isIntegral_coe (hostHalfRoot_add_conj_eq_one H) (isRelTraceOneIdempotentModTwo_hostElement H) 1 Λ'
    (VacProj.mem_vset ⟨Λ'⟩ hU hfg) _ hsd').2 B hIB v hv' f hf.2.theta hf.2.fock hlat
  refine ⟨t, ?_, ((hrd f (t • v) (TensVac.sb_smul _ hv.1)).2 ?_).2⟩
  · rintro rfl
    rw [zero_smul] at ht
    subst ht
    obtain ⟨⟨p, hp⟩, hn⟩ := hf.2.norm
    have := hn p hp
    simp [nrm2] at this
  · rw [(GlobalTheory.T.thetaKernel_testFunction_map_linear_injective_equivariant D V W C _ ((GlobalTheory.T.thetaKernel_orthonormalFrame_inDomain_periodLinear D V W C).2 B hIB).2.1 v hv.1).2.1]
    exact ht
end GlobalTheory.AdTh.VacLine
end
section
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.adelicVacuum_reads_multiple_classicalVacuum : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (r g : ℕ) (hr : W.rank = r) (X : Data D.host.E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r), IsStdChar D ψ (-1) → IsInfFam θ → V.gram = 1 → Even V.rank → IsMod W hr X → IsSympl X bas → ∀ (H : Geo.Tor.Host D.host.E), (H.rt : D.host.E) = D.host.sqrtMinusD → ∀ (ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)) (Λ' : Lt D.host.E V.rank) (L : Lt D.host.E r), V.SigOK → W.SigOK → IsSelfDualC V ΛV → IsSelfDualC W ΛW → (∀ v : Fin V.rank → D.host.E, v ∈ Λ' ↔ (fun j => star (v j)) ∈ ΛV) → (∀ L₀ : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E), L₀ = Submodule.span (𝓞 D.host.E) {w | ∃ a : D.host.E, a ∈ D.host.AA ∧ ∃ v ∈ ΛW, w = a • v} → L = latR hr L₀) → ∀ (x : Frame X.Ψ r) (s : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ), IsONFr X x → IsInvOf W hr X x s → ∀ f, IsVacO ψ θ V W (fun _ => 1) s (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) f → ∀ v : TF V.rank g, IsVac X bas (H.w0 : D.host.E) (tens Λ' L) v → ∃ κ : ℂ, κ ≠ 0 ∧ Reads θ V W hr X bas idx f (κ • v) x := by
  first | exact @GlobalTheory.AdTh.VacLine.vac_reads | exact GlobalTheory.AdTh.VacLine.vac_reads | (intros; apply GlobalTheory.AdTh.VacLine.vac_reads <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.LatVac
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LatVac
variable {D : D7}
variable {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
end GlobalTheory.LatVac
end
end
section
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.VacSign
open GlobalTheory.LatVac
variable {D : D7} {S T : HSp D}
theorem isLatVac_iff_epsW : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (r g : ℕ) (hr : W.rank = r) (X : Data D.host.E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r), IsStdChar D ψ (-1) → IsInfFam θ → V.gram = 1 → Even V.rank → IsMod W hr X → IsSympl X bas → ∀ (H : Geo.Tor.Host D.host.E), (H.rt : D.host.E) = D.host.sqrtMinusD → ∀ (ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)), IsSelfDualC V ΛV → IsSelfDualC W ΛW → ∀ f : WO V W → ℂ, IsThetaFunO ψ V W f → (IsLatVac (heisO ψ V W) (latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True) f ↔ ∀ γ u, IsFinOf V W γ u → u ∈ (latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True) → heisO ψ V W u f = epsW X (H.w0 : D.host.E) (colsR hr γ) • f) := by
  intro D ψ θ V W r g hr X bas idx hψ _ hV _ hX _ H hH ΛV ΛW hΛV hΛW f hf
  have hw0 : (H.w0 : D.host.E) + star (H.w0 : D.host.E) = 1 := by
    have h1 : 2 * (H.w0 : D.host.E) = 1 + D.host.sqrtMinusD := by
      rw [← hH]; exact congrArg Subtype.val H.two_weight_eq_one_add_root
    have h2 := congrArg star h1
    rw [star_mul', star_add, star_one, star_ofNat, SplitIdem.star_eq_conj D D.host.sqrtMinusD,
      D.host.conj_sqrtMinusD] at h2
    linear_combination (1 / 2 : D.host.E) * h1 + (1 / 2 : D.host.E) * h2
  have hw : incA D (H.w0 : D.host.E) + cA D (incA D (H.w0 : D.host.E)) = 1 := by
    rw [DualPairCheck.cA_incA, ← RingHom.map_add, hw0, RingHom.map_one]
  have hΛ : ∀ u ∈ (latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True),
      ∀ u' ∈ (latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True),
        ψ (symplO V W u (incA D (H.w0 : D.host.E) • u')) = 1 :=
    fun u hu u' hu' => char_sympl_eq_one hψ hΛV hΛW hu (smul_mem_latO H.w0 hu')
  have he : ∀ γ, (finTens 1 γ : WO V W) ∈
      (latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True) →
      epsW X (H.w0 : D.host.E) (colsR hr γ) = sgnW ψ (incA D (H.w0 : D.host.E)) (finTens 1 γ : WO V W) := by
    intro γ hγ
    have h1 := sgnW_rat hψ hr X hV hX (H.w0 : D.host.E) γ
    have h2 : sgnW ψ (incA D (H.w0 : D.host.E)) (finTens 1 γ : WO V W) *
        sgnW ψ (incA D (H.w0 : D.host.E)) (finTens 1 γ : WO V W) = 1 := char_half (hΛ _ hγ _ hγ)
    exact mul_left_cancel₀ (char_ne_zero ψ _) (h1.trans h2.symm)
  constructor
  · intro hv γ u hu hm
    rw [isFinOf_iff] at hu
    subst hu
    rw [he γ hm]
    exact (le_of_two_of_half (sgnGroup ψ hw _ hΛ f)
      (fun u hu => ⟨nsmul_mem hu 2, by rw [hv.1 u hu, sgnW_two ψ hw (hΛ u hu u hu), one_smul]⟩)
      (fun e he u hu hh => ⟨hu, by rw [hv.2 e he u hu hh, sgnW_half ψ _ he hh, one_smul]⟩) hm).2
  · intro h
    have hall : ∀ u ∈ (latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True),
        u ∈ sgnGroup ψ hw _ hΛ f := fun u hu =>
      latO_induction (p := fun u => u ∈ sgnGroup ψ hw _ hΛ f)
        (fun α hα M hM => ⟨finTens_mem_latO hα hM, sgn_of_rat hψ.1.1 _ hf.cont
          (fun γ hγ => by rw [h γ _ ((isFinOf_iff _ _).2 rfl) hγ, he γ hγ]) hα hM⟩)
        (zero_mem _) (fun _ _ => add_mem) (fun _ => neg_mem) hu
    refine ⟨fun u hu => ?_, fun e hs u hu hh => ?_⟩
    · rw [(hall _ (nsmul_mem hu 2)).2, sgnW_two ψ hw (hΛ u hu u hu), one_smul]
    · rw [(hall _ hu).2, sgnW_half ψ _ hs hh, one_smul]
end GlobalTheory.VacSign
end
end
section
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.AdTh.SplitClass
open GlobalTheory.SplitScalar
set_option maxHeartbeats 800000
theorem reads_om_split : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (χV χW : (AE D)ˣ →* Circle) (om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)), IsPair ψ θ V W χV χW om → ∀ (r g : ℕ) (hr : W.rank = r) (X : Data D.host.E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r), IsMod W hr X → IsSympl X bas → ∀ (H : Geo.Tor.Host D.host.E), (H.rt : D.host.E) = D.host.sqrtMinusD → ∀ (ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)) (ΛV₁ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (Λ' Λ₁ : Lt D.host.E V.rank) (L : Lt D.host.E r), IsSelfDualC V ΛV → IsSelfDualC V ΛV₁ → IsSelfDualC W ΛW → (∀ v : Fin V.rank → D.host.E, v ∈ Λ' ↔ (fun j => star (v j)) ∈ ΛV) → (∀ v : Fin V.rank → D.host.E, v ∈ Λ₁ ↔ (fun j => star (v j)) ∈ ΛV₁) → (∀ L₀ : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E), L₀ = Submodule.span (𝓞 D.host.E) {w | ∃ a : D.host.E, a ∈ D.host.AA ∧ ∃ v ∈ ΛW, w = a • v} → L = latR hr L₀) → ∀ (x : Frame X.Ψ r) (s : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ), IsONFr X x → IsInvOf W hr X x s → ∀ f, IsVacO ψ θ V W (fun _ => 1) s (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) f → ∀ φ : TF V.rank g, Reads θ V W hr X bas idx f φ x → ∀ (e : AE D) (h : GA D V) (y : (AE D)ˣ), IsSplitIdem D e → SuppAt e V h → IsDetAt e V h y → (∀ u : WO V W, u ∈ (latO V W (ΛV₁ : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True) ↔ ∃ u₀ ∈ (latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True), u = actO V W h 1 u₀) → Reads θ V W hr X bas idx (om (h, 1) f) ((((χW y : Circle) : ℂ)⁻¹ * (Real.sqrt ((((Λ₁ ⊓ Λ').toAddSubgroup.addSubgroupOf Λ₁.toAddSubgroup).index : ℝ) ^ r) : ℂ)) • projA X bas (H.w0 : D.host.E) (tens Λ₁ L) φ) x := by
  intro D ψ θ V W χV χW om hP r g hr X bas idx hX hs H hH ΛV ΛW ΛV₁ Λ' Λ₁ L hΛV hΛV₁ hΛW hΛ' hΛ₁ hL x s hx hxs f hf
    φ hφ e h y he hh hy hmove
  have hψ := hP.weil.std
  have hn := hP.even
  have hw0 : (H.w0 : D.host.E) + cc (H.w0 : D.host.E) = 1 := by
    have h1 : 2 * (H.w0 : D.host.E) = 1 + D.host.sqrtMinusD := by
      rw [← hH]; exact congrArg Subtype.val H.two_weight_eq_one_add_root
    have h2 := congrArg star h1
    rw [star_mul', star_add, star_one, star_ofNat, SplitIdem.star_eq_conj D D.host.sqrtMinusD,
      D.host.conj_sqrtMinusD] at h2
    change (H.w0 : D.host.E) + star (H.w0 : D.host.E) = 1
    linear_combination (1 / 2 : D.host.E) * h1 + (1 / 2 : D.host.E) * h2
  have hwi : IsIntegral ℤ (H.w0 : D.host.E) := H.w0.isIntegral_coe
  obtain ⟨cW, cV, -⟩ := FrameCplx.cplx_of_frame D ψ θ V W r g hr X bas idx hψ hP.inf hP.std hn hX hs x s hx hxs
  obtain ⟨l0, hSD, u0, f0⟩ :=
    LatOf.isLatOf_tens D ψ θ V W r g hr X bas idx hψ hP.inf hP.std hn hX hs ΛV ΛW Λ' L hΛV hΛW hΛ' hL
  obtain ⟨l1, -, u1, f1⟩ :=
    LatOf.isLatOf_tens D ψ θ V W r g hr X bas idx hψ hP.inf hP.std hn hX hs ΛV₁ ΛW Λ₁ L hΛV₁ hΛW hΛ₁ hL
  have lin := reads_linear_injective D ψ θ V W r g hr X bas idx hψ hP.inf hP.std hn hX hs x hx
  have hl := fun f f' φ φ' h h' => (lin f f' φ φ' h h').1
  have Heisenberg₂ := reads_heisO_finOf D ψ θ V W r g hr X bas idx hψ hP.inf hP.std hn hX hs x hx
  have eps0 := VacSign.isLatVac_iff_epsW D ψ θ V W r g hr X bas idx hψ hP.inf hP.std hn hX hs H hH ΛV ΛW hΛV hΛW
  have eps1 := VacSign.isLatVac_iff_epsW D ψ θ V W r g hr X bas idx hψ hP.inf hP.std hn hX hs H hH ΛV₁ ΛW hΛV₁ hΛW
  obtain ⟨a1, a2, a3, -⟩ := TensLat.tens_selfDual_semichar_index _ r X g bas idx _ hs hn _ hwi hw0 L hSD 1 _
    (VacProj.mem_vset ⟨Λ'⟩ u0 f0)
  obtain ⟨b1, b2, b3, -⟩ := TensLat.tens_selfDual_semichar_index _ r X g bas idx _ hs hn _ hwi hw0 L hSD 1 _
    (VacProj.mem_vset ⟨Λ₁⟩ u1 f1)
  have g0 : TensVac.Good X (H.w0 : D.host.E) (tens Λ' L) := ⟨a1, a2, a3⟩
  have g1 : TensVac.Good X (H.w0 : D.host.E) (tens Λ₁ L) := ⟨b1, b2, b3⟩
  obtain ⟨v, hv, hvu⟩ := g0.vac hs
  obtain ⟨v₁, hv₁, -⟩ := g1.vac hs
  have hfin : ∀ z, IsFinOf V W (rowsC hr (-z)) (LatVac.finTens 1 (rowsC hr (-z))) := fun z =>
    (VacSign.isFinOf_iff _ _).2 rfl
  have hrd : ∀ F φ', IsThetaFunO ψ V W F → Reads θ V W hr X bas idx F φ' x → ∀ z,
      Reads θ V W hr X bas idx (heisO ψ V W (LatVac.finTens 1 (rowsC hr (-z))) F) (heisG X bas z φ') x := by
    intro F φ' hF hr' z
    have := Heisenberg₂ F φ' hF hr' _ _ (hfin z)
    rwa [colsR_rowsC, neg_neg] at this
  obtain ⟨κ, rfl⟩ : ∃ κ : ℂ, φ = κ • v := by
    refine hvu φ hφ.1 fun z hz => ?_
    have h1 := (eps0 f hf.2.theta).1 hf.2.lat _ _ (hfin z)
      ((l0.rat _ _ (hfin z)).2 (by rw [colsR_rowsC]; exact neg_mem hz))
    rw [colsR_rowsC, epsW_neg] at h1
    rw [(lin _ _ _ _ (hrd f φ hf.2.theta hφ z) (reads_smul hl hφ _)).2.1 h1, smul_smul, ← sq, (a3 z hz).1, one_smul]
  have hidx : (tens Λ' L).relIndex (tens Λ₁ L) ≠ 0 := by
    intro h0
    have := g1.overlap idx hs hn g0 hv₁ hv
    rw [h0, Nat.cast_zero, zero_mul] at this
    exact zero_ne_one this
  haveI : ((tens Λ' L).addSubgroupOf (tens Λ₁ L)).FiniteIndex := ⟨hidx⟩
  haveI := Fintype.ofFinite (tens Λ₁ L ⧸ (tens Λ' L).addSubgroupOf (tens Λ₁ L))
  obtain ⟨R, hR, hRu⟩ := exists_reps (tens Λ' L) (fun z => z ∈ tens Λ₁ L) Finset.univ
    (fun q : tens Λ₁ L ⧸ (tens Λ' L).addSubgroupOf (tens Λ₁ L) => (q.out : Matrix (Fin V.rank) (Fin r) D.host.E))
    fun z hz => ⟨QuotientAddGroup.mk ⟨z, hz⟩, Finset.mem_univ _,
      AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq'
        (QuotientAddGroup.mk ⟨z, hz⟩ : tens Λ₁ L ⧸ (tens Λ' L).addSubgroupOf (tens Λ₁ L))).symm)⟩
  obtain ⟨c1, c2, c3, -⟩ := VacProj.projA_gphi_eq_sum _ r g _ X bas idx hs hn _ hwi hw0 L hSD ⟨Λ'⟩ ⟨Λ₁⟩ u0 u1 f0 f1
    v hv R hR hRu
  dsimp only at c1 c2 c3
  obtain ⟨z₀, ⟨hz₀, -⟩, -⟩ := hRu 0 (zero_mem _)
  have hc0 : (0 : ℝ) < R.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨z₀, hz₀⟩)
  have hc0' : (R.card : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hsq : (Real.sqrt (R.card : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hc0).ne'
  have hproj : projA X bas (H.w0 : D.host.E) (tens Λ₁ L) (κ • v) =
      κ • projA X bas (H.w0 : D.host.E) (tens Λ₁ L) v := by
    rw [(g1.proj idx hs hn hφ.1 hv₁).2, (g1.proj idx hs hn hv.1 hv₁).2, TensVac.ip_smul_left κ hv.1 hv₁.1, mul_smul]
  have hG := reads_sum hl hφ R (epsW X (H.w0 : D.host.E)) (hrd f _ hf.2.theta hφ)
  have hsum : ∑ z ∈ R, epsW X (H.w0 : D.host.E) z • heisG X bas z (κ • v) =
      (κ * (Real.sqrt (R.card : ℝ) : ℂ)) • (Real.sqrt (R.card : ℝ) : ℂ) •
        projA X bas (H.w0 : D.host.E) (tens Λ₁ L) v := by
    rw [c2, smul_smul, smul_smul, mul_assoc κ, ← Complex.ofReal_mul, Real.mul_self_sqrt hc0.le,
      Complex.ofReal_natCast, mul_inv_cancel_right₀ hc0', Finset.smul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [TensVac.heisG_smul, smul_comm]
  rw [hsum] at hG
  have hGth := FinTranslate.isTheta_sum_heisO_fin D ψ V W hψ.1 f hf.2.theta _ R
    (fun z => LatVac.finTens 1 (rowsC hr (-z))) (epsW X (H.w0 : D.host.E)) fun z _ => (hfin z).1
  have hmem : ∀ z ∈ R, (LatVac.finTens 1 (rowsC hr (-z)) : WO V W) ∈ latO V W (ΛV₁ : Set (Fin V.rank → D.host.E))
      (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True := fun z hz =>
    (l1.rat _ _ (hfin z)).2 (by rw [colsR_rowsC]; exact neg_mem (hR z hz))
  have hdiff : ∀ γ z, (LatVac.finTens 1 γ - LatVac.finTens 1 (rowsC hr (-z)) : WO V W) ∈
      (latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True) ↔
        -colsR hr γ - z ∈ tens Λ' L := by
    intro γ z
    rw [← finTens_sub, l0.rat _ _ ((VacSign.isFinOf_iff _ _).2 rfl), colsR_sub, colsR_rowsC, ← neg_mem_iff]
    congr! 1
    abel
  have hom := om_eq_smul_sum hP.weil hP.inf hP.sigV hP.sigW cV cW hΛV hΛV₁ hΛW he hh hy rfl rfl hmove hf R
    (fun z => LatVac.finTens 1 (rowsC hr (-z))) (epsW X (H.w0 : D.host.E)) hmem (fun z _ => norm_epsW X _ z)
    (fun u hu => by
      obtain ⟨γ, h1, h2⟩ := exists_rat_sub_mem l0.opn hu
      obtain ⟨z, ⟨hz, h3⟩, -⟩ := hRu _ (neg_mem ((l1.rat _ _ ((VacSign.isFinOf_iff _ _).2 rfl)).1 h1))
      refine ⟨z, hz, ?_⟩
      rw [← sub_add_sub_cancel]
      exact add_mem h2 ((hdiff γ z).2 h3))
    (fun z hz z' hz' hm => by
      rw [hdiff, colsR_rowsC, neg_neg] at hm
      exact (hRu z (hR z hz)).unique ⟨hz, by rw [sub_self]; exact zero_mem _⟩ ⟨hz', hm⟩)
    (fun F hF hFl z hz => by
      rw [(eps1 F hF).1 hFl _ _ (hfin z) (hmem z hz), colsR_rowsC, epsW_neg, smul_smul, ← sq, (b3 z (hR z hz)).1,
        one_smul])
    ((eps1 _ hGth).2 fun γ u hu hm => by
      have hz := neg_mem ((l1.rat _ _ hu).1 hm)
      have hth := FinTranslate.isTheta_sum_heisO_fin D ψ V W hψ.1 _ hGth Unit {()} (fun _ => u) (fun _ => 1)
        fun _ _ => hu.1
      rw [Finset.sum_singleton, one_smul] at hth
      have hth' := FinTranslate.isTheta_sum_heisO_fin D ψ V W hψ.1 _ hGth Unit {()} (fun _ => 0)
        (fun _ => epsW X (H.w0 : D.host.E) (colsR hr γ)) fun _ _ => Matrix.ext fun _ _ => (infPart D).map_zero
      rw [Finset.sum_singleton, heisO_zero] at hth'
      refine (lin _ _ _ _ (Heisenberg₂ _ _ hGth hG γ u hu) (reads_smul hl hG _)).2.2 hth hth' ?_
      rw [TensVac.heisG_smul, smul_comm (epsW X _ _), ← epsW_neg]
      congr 1
      conv_rhs => rw [← c3.2.2 _ hz]
      rw [smul_smul, ← sq, (b3 _ hz).1, one_smul])
  have := reads_smul hl hG (((χW y : Circle) : ℂ)⁻¹ * ((Real.sqrt (R.card : ℝ) : ℝ) : ℂ)⁻¹)
  rw [← hom, smul_smul, smul_smul] at this
  rw [hproj, smul_smul, ← Nat.cast_pow, ← c1]
  convert this using 2
  field_simp
end GlobalTheory.AdTh.SplitClass
end
end
section
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.weilDatum_split_place_reads_theta_classically : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (χV χW : (AE D)ˣ →* Circle) (om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)), IsPair ψ θ V W χV χW om → ∀ (r g : ℕ) (hr : W.rank = r) (X : Data D.host.E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r), IsMod W hr X → IsSympl X bas → ∀ (H : Geo.Tor.Host D.host.E), (H.rt : D.host.E) = D.host.sqrtMinusD → ∀ (ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)) (ΛV₁ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (Λ' Λ₁ : Lt D.host.E V.rank) (L : Lt D.host.E r), IsSelfDualC V ΛV → IsSelfDualC V ΛV₁ → IsSelfDualC W ΛW → (∀ v : Fin V.rank → D.host.E, v ∈ Λ' ↔ (fun j => star (v j)) ∈ ΛV) → (∀ v : Fin V.rank → D.host.E, v ∈ Λ₁ ↔ (fun j => star (v j)) ∈ ΛV₁) → (∀ L₀ : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E), L₀ = Submodule.span (𝓞 D.host.E) {w | ∃ a : D.host.E, a ∈ D.host.AA ∧ ∃ v ∈ ΛW, w = a • v} → L = latR hr L₀) → ∀ (x : Frame X.Ψ r) (s : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ), IsONFr X x → IsInvOf W hr X x s → ∀ f, IsVacO ψ θ V W (fun _ => 1) s (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) f → ∀ φ : TF V.rank g, Reads θ V W hr X bas idx f φ x → ∀ (e : AE D) (h : GA D V) (y : (AE D)ˣ), IsSplitIdem D e → SuppAt e V h → IsDetAt e V h y → (∀ u : WO V W, u ∈ (latO V W (ΛV₁ : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True) ↔ ∃ u₀ ∈ (latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True), u = actO V W h 1 u₀) → Reads θ V W hr X bas idx (om (h, 1) f) ((((χW y : Circle) : ℂ)⁻¹ * (Real.sqrt ((((Λ₁ ⊓ Λ').toAddSubgroup.addSubgroupOf Λ₁.toAddSubgroup).index : ℝ) ^ r) : ℂ)) • projA X bas (H.w0 : D.host.E) (tens Λ₁ L) φ) x := by
  first | exact @GlobalTheory.AdTh.SplitClass.reads_om_split | exact GlobalTheory.AdTh.SplitClass.reads_om_split | (intros; apply GlobalTheory.AdTh.SplitClass.reads_om_split <;> assumption)
end
section
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.AdTh.SplitClass
open Formalism.IndefR
theorem om_reads_projA : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (χV χW : (AE D)ˣ →* Circle) (om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)), IsPair ψ θ V W χV χW om → ∀ (r g : ℕ) (hr : W.rank = r) (X : Data D.host.E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r), IsMod W hr X → IsSympl X bas → ∀ (H : Geo.Tor.Host D.host.E), (H.rt : D.host.E) = D.host.sqrtMinusD → ∀ (ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)) (Λ₁ : Lt D.host.E V.rank) (L : Lt D.host.E r), (ΛV : Set (Fin V.rank → D.host.E)) = L0c D V → IsSelfDualC V ΛV → IsSelfDualC W ΛW → (ΛV : Set (Fin V.rank → D.host.E)) = (Formalism.L2.Pj.stdLat D.host.E V.rank : Set (Fin V.rank → D.host.E)) → (∀ L₀ : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E), L₀ = Submodule.span (𝓞 D.host.E) {w | ∃ a : D.host.E, a ∈ D.host.AA ∧ ∃ v ∈ ΛW, w = a • v} → L = latR hr L₀) → ∀ (x : Frame X.Ψ r) (s : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ), IsONFr X x → IsInvOf W hr X x s → ∀ f, IsVacO ψ θ V W (fun _ => 1) s (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) f → ∀ φ : TF V.rank g, Reads θ V W hr X bas idx f φ x → ∀ (e : AE D) (P : Finset (Formalism.L2.DIV.Pl D.host.E)) (h : GA D V) (y : (AE D)ˣ), IsIdemSum e P → SuppAt e V h → IsDetAt e V h y → (∀ v : Fin V.rank → D.host.E, v ∈ Λ₁ ↔ (fun j => star (v j)) ∈ (Formalism.IndefR.Bridge.hLat V (Formalism.IndefR.FWT.fin V h))) → Reads θ V W hr X bas idx (om (h, 1) f) ((((χW y : Circle) : ℂ)⁻¹ * (Real.sqrt ((((Λ₁ ⊓ Formalism.L2.Pj.stdLat D.host.E V.rank).toAddSubgroup.addSubgroupOf Λ₁.toAddSubgroup).index : ℝ) ^ r) : ℂ)) • projA X bas (H.w0 : D.host.E) (tens Λ₁ L) φ) x := by
  intro D ψ θ V W χV χW om hP r g hr X bas idx hX hs H hH ΛV ΛW Λ₁ L hV0 hV hW hstd hL x s hx hinv f hf φ hφ
    e P h y he hsupp hdet hΛ₁
  have hV1 : Bridge.hLat V (FWT.fin V 1) = ΛV := by
    have : FWT.fin V 1 = 1 := map_one (finHom V).rangeRestrict
    rw [this, MovedLat.hLat_one]
    exact SetLike.coe_injective ((GlobalTheory.Member.coe_selfDualLatticeInFrameCoordinates_eq V).trans hV0.symm)
  have hVs : ΛV = Formalism.L2.Pj.stdLat D.host.E V.rank := SetLike.coe_injective hstd
  set S := Formalism.L2.Pj.stdLat D.host.E V.rank with hS
  have hS1 : ∀ v : Fin V.rank → D.host.E, v ∈ S ↔ (fun j => star (v j)) ∈ Bridge.hLat V (FWT.fin V 1) := fun v => by
    rw [hV1, hVs]; exact conj_std v
  have hw0 : (H.w0 : D.host.E) + cc (H.w0 : D.host.E) = 1 := by
    have h1 : 2 * (H.w0 : D.host.E) = 1 + D.host.sqrtMinusD := by
      rw [← hH]; exact congrArg Subtype.val H.two_weight_eq_one_add_root
    have h2 := congrArg star h1
    rw [star_mul', star_add, star_one, star_ofNat, SplitIdem.star_eq_conj D D.host.sqrtMinusD,
      D.host.conj_sqrtMinusD] at h2
    change _ + star (H.w0 : D.host.E) = 1
    linear_combination (1 / 2 : D.host.E) * h1 + (1 / 2 : D.host.E) * h2
  have hlat : ∀ (k : GA D V) (Λ : Lt D.host.E V.rank),
      (∀ v : Fin V.rank → D.host.E, v ∈ Λ ↔ (fun j => star (v j)) ∈ Bridge.hLat V (FWT.fin V k)) →
      SelfD X L ∧ Λ ∈ Vset D.host.E V.rank 1 := fun k Λ hΛ => by
    obtain ⟨-, a, b, c⟩ := LatOf.isLatOf_tens D ψ θ V W r g hr X bas idx hP.weil.std hP.inf hP.std hP.even hX hs _ ΛW Λ L
      (MovedLat.isSelfDualC_hLat V _) hW hΛ hL
    exact ⟨a, VacProj.mem_vset ⟨Λ⟩ b c⟩
  have hLs := (hlat 1 S hS1).1
  have hgood : ∀ Λ ∈ Vset D.host.E V.rank 1, TensVac.Good X (H.w0 : D.host.E) (tens Λ L) := fun Λ hΛ => by
    obtain ⟨a1, a2, a3, -⟩ := TensLat.tens_selfDual_semichar_index _ r X g bas idx _ hs hP.even _
      H.w0.isIntegral_coe hw0 L hLs 1 _ hΛ
    exact ⟨a1, a2, a3⟩
  have hidx : ∀ Λ ∈ Vset D.host.E V.rank 1, ∀ Λ' ∈ Vset D.host.E V.rank 1,
      (((Λ ⊓ Λ').toAddSubgroup.addSubgroupOf Λ.toAddSubgroup).index : ℝ) ^ r = ((tens Λ' L).relIndex (tens Λ L) : ℝ) := by
    intro Λ hΛ Λ' hΛ'
    obtain ⟨-, -, -, -, -, a4⟩ := TensLat.tens_selfDual_semichar_index _ r X g bas idx _ hs hP.even _
      H.w0.isIntegral_coe hw0 L hLs 1 _ hΛ
    rw [a4 _ hΛ', ← AddSubgroup.inf_relIndex_left, Nat.cast_pow]
    rfl
  have hSv := (hlat 1 S hS1).2
  obtain ⟨v, hv, -⟩ := (hgood S hSv).vac hs
  obtain ⟨κ, -, hκ⟩ := GlobalTheory.T.adelicVacuum_reads_multiple_classicalVacuum D ψ θ V W r g hr X bas idx hP.weil.std hP.inf hP.std hP.even hX hs H hH ΛV ΛW S L
    hP.sigV hP.sigW hV hW (hV1 ▸ hS1) hL x s hx hinv f hf v hv
  obtain rfl : φ = κ • v := (reads_linear_injective D ψ θ V W r g hr X bas idx hP.weil.std hP.inf hP.std hP.even hX hs
    x hx f f _ _ hφ hκ).2.1 rfl
  rw [hidx _ (hlat h Λ₁ hΛ₁).2 _ hSv]
  obtain ⟨ι, Q, es, h1, h2, rfl⟩ := PlaceModelSum.isOrthSum_of_isIdemSum he
  have h3 := he.2
  clear he
  induction Q using Finset.induction_on generalizing h y Λ₁ with
  | empty =>
    rw [Finset.sum_empty] at hsupp hdet
    obtain rfl : h = 1 := mt_inj (by
      have := (suppAt_iff _ _ _).1 hsupp
      rw [RingHom.map_zero, add_zero, zero_smul, eq_comm, sub_eq_zero] at this
      exact this)
    obtain rfl : y = 1 := Units.ext (by
      have : (y : AE D) = _ := hdet
      rw [this, zero_mul, zero_add, sub_zero, Units.val_one])
    obtain rfl : Λ₁ = S := Submodule.ext fun v => (hΛ₁ v).trans (hS1 v).symm
    have e1 : om (1, 1) f = f := by
      rw [show ((1, 1) : GA D V × GA D W) = 1 from rfl, map_one]; rfl
    rw [e1, AddSubgroup.relIndex_self, map_one, projA_smul idx hs hP.even (hgood _ hSv) _ hv.1,
      projA_vac idx hs hP.even (hgood _ hSv) hv]
    simpa using hφ
  | insert i Q hi ih =>
    rw [Finset.sum_insert hi] at hsupp hdet h3
    have hsp := h1 i (Finset.mem_insert_self _ _)
    have h1' : ∀ j ∈ Q, IsSplitIdem D (es j) := fun j hj => h1 j (Finset.mem_insert_of_mem hj)
    have h2' : ∀ j ∈ Q, ∀ k ∈ Q, k ≠ j → es j * es k = 0 := fun j hj k hk =>
      h2 j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    have o4 : (∑ j ∈ Q, es j) * (∑ j ∈ Q, es j) = ∑ j ∈ Q, es j :=
      PlaceModelSum.IsOrthSum.idem ⟨ι, Q, es, h1', h2', rfl⟩
    have o7 : es i * ∑ j ∈ Q, es j = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => h2 i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        fun hji => hi (hji ▸ hj)
    set a := es i with ha
    set a' := ∑ j ∈ Q, es j with ha'
    have o1 : a * a = a := hsp.1
    have o3 : a * cA D a = 0 := hsp.2.1
    have o2 : cA D a * cA D a = cA D a := by rw [← RingHom.map_mul, o1]
    have o5 : cA D a' * cA D a' = cA D a' := by rw [← RingHom.map_mul, o4]
    have o8 : cA D a * cA D a' = 0 := by rw [← RingHom.map_mul, o7, RingHom.map_zero]
    rw [RingHom.map_add] at h3
    have o9 : a * cA D a' = 0 := by
      linear_combination (a * cA D a') * h3 - (cA D a' * (cA D a + cA D a')) * o1 -
        (cA D a' * (cA D a + cA D a')) * o7 - a * o8 - a * o5
    have o10 : cA D a * a' = 0 := by
      have := congrArg (cA D) o9
      rwa [RingHom.map_mul, cA_cA, RingHom.map_zero] at this
    have o6 : a' * cA D a' = 0 := by linear_combination h3 - o3 - o9 - o10
    have hε : (a + cA D a) * (a + cA D a) = a + cA D a := by linear_combination o1 + o2 + 2 * o3
    have hcε : cA D (a + cA D a) = a + cA D a := by rw [RingHom.map_add, cA_cA, add_comm]
    obtain ⟨h₀, e₀⟩ := exists_part V hε hcε h
    obtain ⟨h', e'⟩ := exists_part V (ε := 1 - (a + cA D a)) (by linear_combination hε)
      (by rw [RingHom.map_sub, RingHom.map_one, hcε]) h
    have hsupp' := (suppAt_iff _ _ _).1 hsupp
    rw [RingHom.map_add] at hsupp'
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := alg_parts o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 hsupp' e₀ e'
    obtain ⟨y₀, hy₀⟩ := exists_detAt V o1 h₀
    obtain ⟨y', hy'⟩ := exists_detAt V o4 h'
    obtain rfl : y = y₀ * y' := Units.ext (by
      rw [Units.val_mul, show (y : AE D) = _ from hdet, show (y₀ : AE D) = _ from hy₀, show (y' : AE D) = _ from hy', b4])
    have hsplit := hLat_split V hsp b5 b6
    clear e₀ e' b4 b5 b6 hsupp' hsupp hdet
    obtain rfl : h = h₀ * h' := mt_inj (b1.trans (AdelicLatMove.mt_mul V h₀ h').symm)
    obtain ⟨Λ', hΛ'⟩ := exists_conj (Bridge.hLat V (FWT.fin V h'))
    have ih' := ih Λ' h' y' hΛ' h1' h2' ((suppAt_iff _ _ _).2 b3) hy' o6
    have hmv := latO_move V W ΛW h' 1
    rw [mul_one, hV1] at hmv
    have hvac := WeilVacMove.isVacO_om D ψ θ V W χV χW om hP.weil hP.inf (fun _ => 1) (fun _ => 1) s s _ _ _ _ h' 1
      (fun τ => by rw [Matrix.one_mul, Matrix.mul_one]) (fun τ => by
        have : compAt θ τ (Formalism.L2.Theta.mt W 1) = 1 := by
          rw [AdelicLatMove.mt_one]
          exact Matrix.map_one _ (RingHom.map_zero ((θ τ).comp (infPart D))) (RingHom.map_one ((θ τ).comp (infPart D)))
        rw [this, Matrix.one_mul, Matrix.mul_one]) hmv f hf
    have hc := GlobalTheory.T.weilDatum_split_place_reads_theta_classically D ψ θ V W χV χW om hP r g hr X bas idx hX hs H hH _ ΛW _ Λ' Λ₁ L
      (MovedLat.isSelfDualC_hLat V _) (MovedLat.isSelfDualC_hLat V _) hW hΛ' hΛ₁ hL x s hx hinv _ hvac _ ih' a h₀ y₀ hsp
      ((suppAt_iff _ _ _).2 b2) hy₀ (latO_move V W ΛW h₀ h')
    have hle : tens Λ' L ≤ (tens Λ' L ⊓ tens S L) ⊔ (tens Λ' L ⊓ tens Λ₁ L) := tens_le L fun u hu => by
      obtain ⟨t, t1, t2, t3⟩ := hsplit _ ((hΛ' u).1 hu)
      refine ⟨fun j => star (t j), (hS1 _).2 ?_, (hΛ' _).2 ?_, (hΛ₁ _).2 ?_⟩
      · simpa only [star_star] using t1
      · simpa only [star_star] using t2
      · convert t3 using 1
        funext j
        simp only [Pi.sub_apply, star_sub, star_star]
    rw [hidx _ (hlat _ Λ₁ hΛ₁).2 _ (hlat _ Λ' hΛ').2, proj_step idx hs hP.even (hgood _ hSv) (hgood _ (hlat _ Λ' hΛ').2)
      (hgood _ (hlat _ Λ₁ hΛ₁).2) hle hv] at hc
    have e1 : om (h₀ * h', 1) f = om (h₀, 1) (om (h', 1) f) := by
      rw [show ((h₀ * h', 1) : GA D V × GA D W) = (h₀, 1) * (h', 1) from Prod.ext rfl (mul_one _).symm, map_mul]; rfl
    rw [e1, map_mul, Circle.coe_mul, mul_inv]
    exact hc
end GlobalTheory.AdTh.SplitClass
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (χV χW : (AE D)ˣ →* Circle) (om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)), IsPair ψ θ V W χV χW om → ∀ (r g : ℕ) (hr : W.rank = r) (X : Data D.host.E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r), IsMod W hr X → IsSympl X bas → ∀ (H : Geo.Tor.Host D.host.E), (H.rt : D.host.E) = D.host.sqrtMinusD → ∀ (ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)) (Λ₁ : Lt D.host.E V.rank) (L : Lt D.host.E r), (ΛV : Set (Fin V.rank → D.host.E)) = L0c D V → IsSelfDualC V ΛV → IsSelfDualC W ΛW → (ΛV : Set (Fin V.rank → D.host.E)) = (Formalism.L2.Pj.stdLat D.host.E V.rank : Set (Fin V.rank → D.host.E)) → (∀ L₀ : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E), L₀ = Submodule.span (𝓞 D.host.E) {w | ∃ a : D.host.E, a ∈ D.host.AA ∧ ∃ v ∈ ΛW, w = a • v} → L = latR hr L₀) → ∀ (x : Frame X.Ψ r) (s : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ), IsONFr X x → IsInvOf W hr X x s → ∀ f, IsVacO ψ θ V W (fun _ => 1) s (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) f → ∀ φ : TF V.rank g, Reads θ V W hr X bas idx f φ x → ∀ (e : AE D) (P : Finset (Formalism.L2.DIV.Pl D.host.E)) (h : GA D V) (y : (AE D)ˣ), IsIdemSum e P → SuppAt e V h → IsDetAt e V h y → (∀ v : Fin V.rank → D.host.E, v ∈ Λ₁ ↔ (fun j => star (v j)) ∈ (Formalism.IndefR.Bridge.hLat V (Formalism.IndefR.FWT.fin V h))) → Reads θ V W hr X bas idx (om (h, 1) f) ((((χW y : Circle) : ℂ)⁻¹ * (Real.sqrt ((((Λ₁ ⊓ Formalism.L2.Pj.stdLat D.host.E V.rank).toAddSubgroup.addSubgroupOf Λ₁.toAddSubgroup).index : ℝ) ^ r) : ℂ)) • projA X bas (H.w0 : D.host.E) (tens Λ₁ L) φ) x := by
  first | exact @GlobalTheory.AdTh.SplitClass.om_reads_projA | exact GlobalTheory.AdTh.SplitClass.om_reads_projA | (intros; apply GlobalTheory.AdTh.SplitClass.om_reads_projA <;> assumption)
