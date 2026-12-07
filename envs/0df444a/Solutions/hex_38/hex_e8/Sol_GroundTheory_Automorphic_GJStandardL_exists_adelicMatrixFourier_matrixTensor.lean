-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.exists_adelicMatrixFourier_matrixTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:33:34.657909+00:00
-- url     : https://prove2.me/submissions/129a65a4-a1a2-4598-9ddf-8625f7ec2a9d

import Mathlib
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_dc.hex_bc.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLFourier
import Theorems.hex_f6.hex_b1.Thm_GroundTheory_Automorphic_GJStandardL_finConstF_ne_zero
import Theorems.hex_46.hex_e2.Thm_GroundTheory_Automorphic_GJStandardL_finiteFourierPi_tensorFin
import Theorems.hex_91.hex_4c.Thm_GroundTheory_Automorphic_GJStandardL_entriesAtT_finPartPi_matrixCoordT
import Theorems.hex_02.hex_f0.Thm_GroundTheory_Automorphic_GJMatrix_adelicFourierPi_schwartzBruhatTensorPi
import Theorems.hex_f9.hex_f9.Thm_GroundTheory_Automorphic_GJMatrix_adelicMatrixFourier_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding Matrix
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal ValuativeRel nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal GJMatrix GroundTheory.Global GroundTheory.LocalField
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution : ∃ C : ℂ, C ≠ 0 ∧
    ∀ (φ : 𝓢(Fin n × Fin n → mixedSpace K, ℂ)) (S : Finset (HeightOneSpectrum (𝓞 K)))
      (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ),
      (∀ v ∈ S, IsSchwartzBruhat (Φ v)) → (∀ v ∉ S, Φ v = integralIndicator (v.adicCompletion K) n) →
        adelicMatrixFourier K (matrixTensor φ Φ) =
          C • matrixTensor (archMatrixFourier φ) (fun v ↦ localMatrixFourier (localAdelicChar K v) (Φ v)) := by
  refine ⟨(finConstF K n : ℂ), Complex.ofReal_ne_zero.2 finConstF_ne_zero, fun φ S Φ hS h0 ↦ ?_⟩
  funext y
  have hcoord : coordFun (matrixTensor φ Φ) = schwartzBruhatTensorPi φ (tensorFin Φ) := by
    funext z
    rfl
  rw [adelicMatrixFourier_eq, hcoord, adelicFourierPi_schwartzBruhatTensorPi, Pi.smul_apply, smul_eq_mul]
  show (mixedFourierPiSchwartz K φ) (infPartPi (matrixCoordT y)) *
      finiteFourierPi K (tensorFin Φ) (finPartPi (matrixCoordT y)) = _
  rw [finiteFourierPi_tensorFin S Φ hS h0, matrixTensor]
  simp_rw [entriesAtT_finPartPi_matrixCoordT]
  have harch : archSchwartz (archMatrixFourier φ) (archMat y) =
      (mixedFourierPiSchwartz K φ) (infPartPi (matrixCoordT y)) := by
    rw [archSchwartz, archMatrixFourier, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    rfl
  rw [harch]
  ring
end GroundTheory.Automorphic.GJStandardL
