-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ggeo.DualFibre.fderiv_eq_zero_of_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:16:06.140768+00:00
-- url     : https://prove2.me/submissions/55ec569d-f8e4-4a2d-8ae2-0db38770bcc7

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_b9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqZeroOfFderivEqZero
import Definitions.hex_ad.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ContinuousOnValue
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_7a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LiftIdempotentEqOfSameComplexComponent
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSectionsProportionalOfCoordinates
import Definitions.hex_9d.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicUniformizationDiffUnique
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_ComplexPoints_top_le_preimage_basicOpen_iff
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_c8.hex_67.Thm_GlobalTheory_top_le_preimage_basicOpen_iff
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2
import Theorems.hex_b1.hex_02.Thm_P2M_GlobalTheory_valAt__pow_e372e8ea15a8
import Theorems.hex_36.hex_3f.Thm_P2M_GlobalTheory_valAt__res_db2aea6d876c
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.DualFibre
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
namespace GlobalTheory.CompanionTheory.Ggeo.DualFibre
theorem _root_.solution (D : Fin g → ℂ) (U : A.left.Opens) (hU : IsAffineOpen U)
    (h0 : ⊤ ≤ (u.ex 0).left ⁻¹ᵁ U)
    (hD : ∀ f : Γ(A.left, U), fderiv ℂ (fun z => valAt' (u.ex z).left U f) 0 D = 0)
    (U₁ : A.left.Opens) (f : Γ(A.left, U₁)) (h1 : ⊤ ≤ (u.ex 0).left ⁻¹ᵁ U₁) :
    fderiv ℂ (fun z => valAt' (u.ex z).left U₁ f) 0 D = 0 := by
  have m0 := (GlobalTheory.top_le_preimage_iff_mem _ _).1 h0
  have m1 := (GlobalTheory.top_le_preimage_iff_mem _ _).1 h1
  obtain ⟨q, hq1, hq0⟩ := hU.exists_basicOpen_le (V := U₁) ⟨_, m1⟩ m0
  have hBU : A.left.basicOpen q ≤ U := A.left.basicOpen_le q
  have hB0 : ⊤ ≤ (u.ex 0).left ⁻¹ᵁ A.left.basicOpen q := (GlobalTheory.top_le_preimage_iff_mem _ _).2 hq0
  have hloc := hU.isLocalization_basicOpen q
  obtain ⟨n, p, e⟩ := IsLocalization.Away.surj (S := Γ(A.left, A.left.basicOpen q)) q (resG _ hq1 f)
  have e' : resG _ hq1 f * resG _ hBU (q ^ n) = resG _ hBU p := by
    rw [map_pow]
    exact e
  have hval : ∀ z, ⊤ ≤ (u.ex z).left ⁻¹ᵁ A.left.basicOpen q →
      valAt' (u.ex z).left U₁ f * valAt' (u.ex z).left U (q ^ n) = valAt' (u.ex z).left U p := by
    intro z hz
    have := congrArg (valAt' (u.ex z).left (A.left.basicOpen q)) e'
    rwa [GlobalTheory.valAt'_mul, GlobalTheory.valAt'_res _ _ _ hz, GlobalTheory.valAt'_res _ _ _ hz, GlobalTheory.valAt'_res _ _ _ hz] at this
  have hev : ∀ᶠ z in 𝓝 (0 : Fin g → ℂ), ⊤ ≤ (u.ex z).left ⁻¹ᵁ A.left.basicOpen q :=
    (u.hol _ 0).1.mem_nhds hB0
  have df : DifferentiableAt ℂ (fun z => valAt' (u.ex z).left U₁ f) 0 :=
    (u.hol U₁ f).2.differentiableAt ((u.hol U₁ f).1.mem_nhds h1)
  have dqn : DifferentiableAt ℂ (fun z => valAt' (u.ex z).left U (q ^ n)) 0 :=
    (u.hol U (q ^ n)).2.differentiableAt ((u.hol U (q ^ n)).1.mem_nhds h0)
  have H := (df.hasFDerivAt.mul dqn.hasFDerivAt).congr_of_eventuallyEq
    (f₁ := fun z => valAt' (u.ex z).left U p) (hev.mono fun z hz => (hval z hz).symm)
  have H2 := congrArg (fun T => T D) H.fderiv
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hD, smul_eq_mul, mul_zero,
    zero_add] at H2
  have hne : valAt' (u.ex 0).left U (q ^ n) ≠ 0 := by
    rw [GlobalTheory.valAt'_pow _ h0]
    exact pow_ne_zero _ ((GlobalTheory.top_le_preimage_basicOpen_iff _ U q).1 hB0)
  exact (mul_eq_zero.1 H2.symm).resolve_left hne
end GlobalTheory.CompanionTheory.Ggeo.DualFibre
