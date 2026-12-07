-- Prove2me | solution 1 for GlobalTheory.T.schwartz_norm_form_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:40:28.55375+00:00
-- url     : https://prove2.me/submissions/4d0d0291-0ac3-487e-96bf-6b0d904851d5

import Mathlib
import Definitions.hex_b8.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzNormFormPullback
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_b6.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzNormFormPullbackStatement
import Theorems.hex_7f.hex_38.Thm_GlobalTheory_CompanionTheory_NormSB_comp_norm_mem_schwartzBruhat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)] (f : F → ℂ), f ∈ schwartzBruhat F → (fun x : E => f (Algebra.norm F x)) ∈ schwartzBruhat E := by
  first | exact @GlobalTheory.CompanionTheory.NormSB.comp_norm_mem_schwartzBruhat | exact GlobalTheory.CompanionTheory.NormSB.comp_norm_mem_schwartzBruhat | (intros; apply GlobalTheory.CompanionTheory.NormSB.comp_norm_mem_schwartzBruhat <;> assumption)
end _root_.GlobalTheory.T
