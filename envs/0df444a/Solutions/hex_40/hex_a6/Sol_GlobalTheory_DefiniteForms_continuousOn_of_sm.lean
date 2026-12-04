-- Prove2me | solution 1 for GlobalTheory.DefiniteForms.continuousOn_of_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:15:12.992773+00:00
-- url     : https://prove2.me/submissions/ed613419-4e9b-4aa6-b626-9ba861fc9d82

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRep
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_2f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalEigenspaceSumSqInvariantFieldsAStatement
import Definitions.hex_79.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalKerAevalOfEigenspacesStatement
import Definitions.hex_99.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothOfFiniteDimensionalTranslationStableStatement
import Definitions.hex_9a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticGelfandInvariantEqNegSumSqDefiniteStatement
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteHermitianEqPmGramUnitaryCompactStatement
import Definitions.hex_ef.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntertwineAeval
import Definitions.hex_32.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulAntiOfUnitary
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_SmoothForms_Bracket_unitary_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefiniteForms
open GlobalTheory.SmoothForms Filter Topology
open scoped ContDiff
variable {𝔸 L G : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [Group G] {σ : 𝔸 →ₗ[ℝ] 𝔸} {j : L →ₗ[ℝ] 𝔸} {s : 𝔸 → G}
namespace GlobalTheory.DefiniteForms
theorem _root_.solution (H : IsLieData σ j s) (hl : HasLog σ j) {φ : G → ℂ} (hφ : Sm (expMap j s) φ) (g : G) :
    ContinuousOn (fun u => φ (g * s u)) {u | σ u * u = 1} := by
  obtain ⟨Λ, h1, h2, -⟩ := hl
  intro u₀ hu₀
  have hu₀' : σ u₀ * u₀ = 1 := hu₀
  have hm : Continuous fun u : 𝔸 => σ u₀ * u := continuous_const.mul continuous_id
  have ht : Tendsto (fun u => σ u₀ * u) (𝓝 u₀) (𝓝 1) := by
    have := hm.tendsto u₀
    rwa [hu₀'] at this
  have h4 : ContinuousAt (fun u => Λ (σ u₀ * u)) u₀ :=
    ContinuousAt.comp (g := Λ) (by rw [hu₀']; exact h1.continuousAt) hm.continuousAt
  have h5 : ContinuousAt (fun u => φ (g * s u₀ * expMap j s (Λ (σ u₀ * u)))) u₀ :=
    (hφ (g * s u₀)).continuous.continuousAt.comp h4
  have key : ∀ u, (σ (σ u₀ * u) * (σ u₀ * u) = 1 → NormedSpace.exp (j (Λ (σ u₀ * u))) = σ u₀ * u) → σ u * u = 1 →
      φ (g * s u) = φ (g * s u₀ * expMap j s (Λ (σ u₀ * u))) := fun u hp hu => by
    have hu' := unitary_mul H (unitary_anti H hu₀') hu
    rw [expMap, hp hu', mul_assoc, ← H.mul _ _ hu₀' hu', ← mul_assoc, mul_anti_of_unitary hu₀', one_mul]
  refine h5.continuousWithinAt.congr_of_eventuallyEq ?_ (key u₀ (ht.eventually h2).self_of_nhds hu₀')
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ht.eventually h2), self_mem_nhdsWithin] with u a b using key u a b
end GlobalTheory.DefiniteForms
