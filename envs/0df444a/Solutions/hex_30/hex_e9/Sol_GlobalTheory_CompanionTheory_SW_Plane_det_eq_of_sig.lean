-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Plane.det_eq_of_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:12:56.453157+00:00
-- url     : https://prove2.me/submissions/6a0c9ff2-d358-463c-8a36-9bfa904f6daa

import Mathlib
import Definitions.hex_1b.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensitiesHermitianRepresentation
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_dc.hex_5d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_NDDefs
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_47.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonrepresentedSignatureObstruction
import Definitions.hex_e2.hex_77.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureAddBlockAnisotropic
import Definitions.hex_56.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureZero
import Definitions.hex_fd.hex_6f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalDensitiesBoundedAlmostAll
import Definitions.hex_72.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandherrAndLandherrSt
import Definitions.hex_fd.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwMeasPlaneOfNotRepresented
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_1c.hex_6e.Thm_GlobalTheory_HermAdelicNorm_congr_of_hasSignature
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_c6.hex_ed.Thm_ReciprocityTheory_L2DbarEstimates_Ck_normSq
import Theorems.hex_86.hex_2f.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_normSq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Plane
open Matrix GlobalTheory.CompanionTheory.WeilSiegel.NoFrame.Hasse
namespace GlobalTheory.CompanionTheory.SW.Plane
theorem _root_.solution {A D : Matrix (Fin 2) (Fin 2) ℂ} {p q : ℕ} (hA : Formalism.UG.HasSignature A p q)
    (hD : Formalism.UG.HasSignature D p q) : ∃ r : ℝ, 0 < r ∧ D.det = r * A.det := by
  obtain ⟨Q, hQ, e⟩ := GlobalTheory.HermAdelicNorm.congr_of_hasSignature hA hD
  refine ⟨Complex.normSq Q.det, Complex.normSq_pos.2 hQ, ?_⟩
  have h1 : (Q.map (starRingEnd ℂ)).det = starRingEnd ℂ Q.det := (RingHom.map_det (starRingEnd ℂ) Q).symm
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h1, Complex.normSq_eq_conj_mul_self]
  ring
end GlobalTheory.CompanionTheory.SW.Plane
