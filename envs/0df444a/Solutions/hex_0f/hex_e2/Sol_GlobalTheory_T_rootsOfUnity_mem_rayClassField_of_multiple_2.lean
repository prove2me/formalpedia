-- Prove2me | solution 2 for GlobalTheory.T.rootsOfUnity_mem_rayClassField_of_multiple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:06:50.36865+00:00
-- url     : https://prove2.me/submissions/e71f0cac-c089-4796-9ce5-28b226784ea5

import Mathlib
import Definitions.hex_89.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityMemRayClassFieldOfMultiple
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootsOfUnityMemRayClassFieldOfMultipleStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b0.hex_40.Thm_GlobalTheory_Mem_RayZeta_root_mem_rayField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K M L : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Field L] [NumberField L] [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L] [IsGalois K L] (𝔮 : Ideal (𝓞 K)) (p : ℕ), p ≠ 0 → 𝔮 ≤ Ideal.span {(p : 𝓞 K)} → IsRayField K M 𝔮 → Subgroup.closure {σ : L ≃ₐ[K] L | ∃ v : HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ 𝔮 ∧ IsFrob L v σ} = ⊤ → (∀ (I : Ideal (𝓞 K)) (α β : 𝓞 K), RayPair 𝔮 α β → I * Ideal.span {β} = Ideal.span {α} → Ideal.absNorm I ≡ 1 [MOD p]) → ∀ ζ : L, ζ ^ p = 1 → ζ ∈ Set.range (algebraMap M L) := by
  first | exact @GlobalTheory.Mem.RayZeta.root_mem_rayField | exact GlobalTheory.Mem.RayZeta.root_mem_rayField | (intros; apply GlobalTheory.Mem.RayZeta.root_mem_rayField <;> assumption)
end _root_.GlobalTheory.T
