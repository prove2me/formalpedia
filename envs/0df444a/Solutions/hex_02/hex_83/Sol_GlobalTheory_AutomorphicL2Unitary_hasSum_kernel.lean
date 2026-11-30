-- Prove2me | solution 1 for GlobalTheory.AutomorphicL2Unitary.hasSum_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:00:15.791122+00:00
-- url     : https://prove2.me/submissions/5d34c90e-58aa-4b80-8bfb-a2258162172e

import Mathlib
import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DiscreteTopologyRationalPointsHermitianSpace
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Theorems.hex_71.hex_a3.Thm_GlobalTheory_AutomorphicL2Unitary_finite_support_kernel
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Theta_PhiYupTied_kernel
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.AutomorphicL2Unitary
variable {G : Type*} [Group G] (Γ : Subgroup G)
variable {Γ}
variable [TopologicalSpace G] [IsTopologicalGroup G]
namespace GlobalTheory.AutomorphicL2Unitary
theorem _root_.solution [T2Space G] [DiscreteTopology Γ] {f : G → ℂ} (hf : HasCompactSupport f) (x y : G) :
    HasSum (fun γ : Γ => f (x⁻¹ * γ * y)) (kernel Γ f x y) :=
  (summable_of_hasFiniteSupport (finite_support_kernel hf x y)).hasSum
end GlobalTheory.AutomorphicL2Unitary
