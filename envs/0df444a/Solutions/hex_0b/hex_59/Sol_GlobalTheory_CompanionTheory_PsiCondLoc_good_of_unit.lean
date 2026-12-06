-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PsiCondLoc.good_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:40:53.956906+00:00
-- url     : https://prove2.me/submissions/f6097d6d-95b3-40cf-97f7-a23da7fb1578

import Mathlib
import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_0e.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCovering_NCovAd
import Definitions.hex_09.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraMore
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition
import Theorems.hex_59.hex_86.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_single_self
import Theorems.hex_65.hex_56.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_single_ne
import Theorems.hex_3f.hex_11.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_mul_single
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PsiCondLoc
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain Filter Topology Metric
open Formalism.L2.SG.Pf.RescaleCore.NCov.AdCocptW
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.PsiCondLoc
theorem _root_.solution {ψ : AddChar (AF F) ℂ} {α : 𝓞 F}
    (hk : ∀ y ∈ Formalism.UG.intAd F, ψ (pairA F 0 (algebraMap F (Af F) (α : F) * y)) = 1)
    (v : HeightOneSpectrum (𝓞 F)) (hα : α ≠ 0)
    (hv : algebraMap F (Fv F v) ((α : F)⁻¹) ∈ v.adicCompletionIntegers F) {a : Fv F v}
    (ha : a ∈ v.adicCompletionIntegers F) : psiV F ψ v a = 1 := by
  have hα0 : (α : F) ≠ 0 := by exact_mod_cast hα
  have hy : singleV F v (algebraMap F (Fv F v) ((α : F)⁻¹) * a) ∈ Formalism.UG.intAd F := by
    intro w
    by_cases h : w = v
    · subst h
      rw [single_self]
      exact mul_mem hv ha
    · rw [single_ne v _ h]
      exact zero_mem _
  have e : algebraMap F (Af F) (α : F) * singleV F v (algebraMap F (Fv F v) ((α : F)⁻¹) * a) = singleV F v a := by
    rw [mul_single]
    congr 1
    have e1 : (algebraMap F (Af F) (α : F)) v = algebraMap F (Fv F v) (α : F) := rfl
    rw [e1, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα0, map_one, one_mul]
  have := hk _ hy
  rwa [e] at this
end GlobalTheory.CompanionTheory.PsiCondLoc
