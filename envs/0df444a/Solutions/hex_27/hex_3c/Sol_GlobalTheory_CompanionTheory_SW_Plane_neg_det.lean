-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Plane.neg_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:35:18.46413+00:00
-- url     : https://prove2.me/submissions/92d80e2e-1771-4ec9-af37-b2b34bfa130b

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
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CompanionTheory_SW_Plane_det_eq_of_sig
import Theorems.hex_c6.hex_1b.Thm_CompanionTheory_SWFin_le
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le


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
theorem _root_.solution {A : Matrix (Fin 2) (Fin 2) ℂ} {p q : ℕ} (h : Formalism.UG.HasSignature A p q) {δ : ℝ}
    (hdet : A.det = δ) (s : Fin 2 → ℝ)
    (hs : Formalism.UG.HasSignature (Matrix.diagonal fun i => (s i : ℂ)) p q) (hneg : s 0 * s 1 < 0) : δ < 0 := by
  obtain ⟨r, hr, e⟩ := det_eq_of_sig h hs
  rw [Matrix.det_diagonal, Fin.prod_univ_two, hdet] at e
  have e' : s 0 * s 1 = r * δ := by exact_mod_cast e
  rw [e'] at hneg
  by_contra hc
  exact absurd hneg (not_lt.2 (mul_nonneg hr.le (not_lt.1 hc)))
end GlobalTheory.CompanionTheory.SW.Plane
