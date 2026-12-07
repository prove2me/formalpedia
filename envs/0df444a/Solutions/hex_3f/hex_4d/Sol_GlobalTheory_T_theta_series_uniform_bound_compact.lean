-- Prove2me | solution 1 for GlobalTheory.T.theta_series_uniform_bound_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:35:52.773887+00:00
-- url     : https://prove2.me/submissions/978aa4a4-2281-42b0-8ec7-ab8173c770d2

import Mathlib
import Definitions.hex_71.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSeriesUniformBoundCompact
import Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
import Definitions.hex_e0.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureAdelicFunctionFormulaStatement
import Definitions.hex_4c.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedDenominatorsCompactIdeleSetStatement
import Definitions.hex_01.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSeriesUniformBoundCompactStatement
import Theorems.hex_9c.hex_27.Thm_GlobalTheory_CompanionTheory_BasePsi_th_pure_rv_zero_bound
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global PositivityTheory.Rg.Base1 GlobalTheory.CompanionTheory.BasePsi
open scoped ENNReal NNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∀ θ : ℝ →+* Ainf F, Continuous θ → ∀ r : ℝ → (AF F)ˣ, IsRay θ r →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (G : Ainf F → ℝ) (g : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ),
    Continuous G → HasCompactSupport G → (∀ v ∈ S, Continuous (g v) ∧ HasCompactSupport (g v)) →
    ∀ D : Set (AF F)ˣ, IsCompact D → ∃ C : ℝ≥0, ∀ u ∈ D, ∀ δ : ℝ, 0 < δ →
      ENNReal.ofReal (δ ^ Module.finrank ℚ F) * th (PositivityTheory.Rg.Base1.pure S G g fun v => rv v 0) (u * r δ) ≤ C := by
  first | exact @GlobalTheory.CompanionTheory.BasePsi.th_pure_rv_zero_bound | exact GlobalTheory.CompanionTheory.BasePsi.th_pure_rv_zero_bound | (intros; apply GlobalTheory.CompanionTheory.BasePsi.th_pure_rv_zero_bound <;> assumption)
end _root_.GlobalTheory.T
