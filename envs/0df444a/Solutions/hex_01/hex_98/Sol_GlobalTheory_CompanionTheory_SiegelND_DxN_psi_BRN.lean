-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.DxN.psi_BRN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:04:52.727488+00:00
-- url     : https://prove2.me/submissions/3e22a39f-dcf6-4608-bde6-2db24a44353d

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_5c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsLocalApproximateIdentity
import Definitions.hex_e0.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SelfDualTransport
import Definitions.hex_38.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicMeasureEulerProductDecomposition
import Theorems.hex_27.hex_60.Thm_GlobalTheory_CompanionTheory_SiegelND_DxN_dot_kronecker
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_74.hex_e0.Thm_GlobalTheory_CompanionTheory_SW_CoordMat_trace_hR
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.DxN
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Fth
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix GroundTheory.Heights₂.Theta
open GlobalTheory.CompanionTheory.SW.BB GlobalTheory.CompanionTheory.SW.CoordMat
open scoped TensorProduct ENNReal Matrix NumberField.AdeleRing Kronecker
attribute [local instance 100000] GroundTheory.Global.measurableSpace_adeleRing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SiegelND.DxN
theorem _root_.solution (σ : E →ₐ[F] E) {M d n : ℕ} (J : Matrix (Fin M) (Fin M) E) (b : Module.Basis (Fin d) F E)
    (ψ : AddChar (AF F) ℂ) (ξ : F)
    (hξ : ∀ x : AF F, ψ x = ((adelicChar F (algebraMap F (AF F) ξ * x) : Circle) : ℂ))
    (X Y : Fin n → Fin M → AF F ⊗[F] E) :
    ψ (BR (AF F) σ J X Y) = chiG (ξ • gramN σ J b n) (cvN (AF F) b X) (cvN (AF F) b Y) := by
  haveI : FiniteDimensional F E := Module.Finite.of_basis b
  have h1 : BR (AF F) σ J X Y = cvN (AF F) b X ⬝ᵥ
      (gramN σ J b n).map (algebraMap F (AF F)) *ᵥ cvN (AF F) b Y := by
    rw [gramN, dot_kronecker (algebraMap F (AF F))]
    exact Finset.sum_congr rfl fun a _ => trace_hR (AF F) σ J b (X a) (Y a)
  have h2 : (ξ • gramN σ J b n).map (algebraMap F (AF F)) =
      algebraMap F (AF F) ξ • (gramN σ J b n).map (algebraMap F (AF F)) := by
    ext p q
    exact map_mul (algebraMap F (AF F)) ξ (gramN σ J b n p q)
  rw [hξ, h1, chiG, h2, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
end GlobalTheory.CompanionTheory.SiegelND.DxN
