-- Prove2me | solution 1 for GlobalTheory.T.norm_group_index_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:31:58.78948+00:00
-- url     : https://prove2.me/submissions/7900bb86-93f0-4aea-845f-2cd54ee5278f

import Mathlib
import Definitions.hex_68.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormGroupIndexTwo
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_a2.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormGroupIndexTwoStatement
import Theorems.hex_a9.hex_e6.Thm_GlobalTheory_CompanionTheory_GaussLam_localZeta_comp_norm_half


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
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)] (η : Fˣ →* ℂˣ), Continuous η → (∀ a : Fˣ, ((η a : ℂˣ) : ℂ) = nsg E (a : F)) → ∀ κ : ℝ, FibProp F E κ → ∀ f : F → ℂ, f ∈ schwartzBruhat F → localZeta (fun x : E => f (Algebra.norm F x)) 1 (1 / 2) = (κ / 2 : ℂ) * (localZeta f 1 (1 / 2) + localZeta f η (1 / 2)) := by
  first | exact @GlobalTheory.CompanionTheory.GaussLam.localZeta_comp_norm_half | exact GlobalTheory.CompanionTheory.GaussLam.localZeta_comp_norm_half | (intros; apply GlobalTheory.CompanionTheory.GaussLam.localZeta_comp_norm_half <;> assumption)
end _root_.GlobalTheory.T
