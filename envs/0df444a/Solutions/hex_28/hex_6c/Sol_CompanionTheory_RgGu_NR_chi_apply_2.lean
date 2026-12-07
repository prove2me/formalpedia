-- Prove2me | solution 2 for CompanionTheory.RgGu.NR.chi_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:43:47.0725+00:00
-- url     : https://prove2.me/submissions/86542540-7958-4312-b0a4-a04959168cda

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantModulus
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Mathlib
import Definitions.hex_63.hex_55.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DualClassInvolutiveImports
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_e7.hex_44.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SomeRed
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_MirFourier_chi_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR
open SomeRed
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem solution (d : ℕ) (s : ℝ) (g : Levi k fun _ : Fin 2 => Fin d) :
    (chi k d s g : ℂ) = ((nabs k (Matrix.GeneralLinearGroup.det (g 0)) : ℝ) : ℂ) ^ (-(s : ℂ)) *
      ((nabs k (Matrix.GeneralLinearGroup.det (g 1)) : ℝ) : ℂ) ^ (s : ℂ) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
