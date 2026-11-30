-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PresSobA.limit_sob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:20:15.08413+00:00
-- url     : https://prove2.me/submissions/a400bc04-7d60-41ae-addc-594a9aaa9740

import Mathlib
import Definitions.hex_b6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartAndRightWordsSmooth
import Definitions.hex_a7.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixExpCurveDerivativeStatement
import Definitions.hex_47.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularRepresentationContinuousStatement
import Definitions.hex_c5.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LpIntegralAePointwiseStatement
import Definitions.hex_a6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ApproximateIdentityExistsStatement
import Definitions.hex_55.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationDifferentiableStatement
import Definitions.hex_f4.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationRightTranslateStatement
import Definitions.hex_ff.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationEvaluationContinuousStatement
import Definitions.hex_67.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeRightBasisExpansionStatement
import Definitions.hex_58.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L2LimitEqPointwiseLimitHoldsStatement
import Definitions.hex_84.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftConvolutionApproximationStatement
import Definitions.hex_9d.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MollificationAeEqConvolutionStatement
import Definitions.hex_5b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedDerivativeSystemSmoothStatement
import Definitions.hex_c9.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightTranslateDerivativeIntegralStatement
import Definitions.hex_a7.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSequenceUniformCauchyStatement
import Definitions.hex_31.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformLimitRightDerivativesStatement
import Definitions.hex_41.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RwAppend
import Definitions.hex_c2.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSpacePreserved
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_bc.hex_72.Thm_GlobalTheory_T_l2_limit_eq_pointwise_limit_holds
import Theorems.hex_a2.hex_2a.Thm_GlobalTheory_T_sobolev_sequence_uniform_cauchy
import Theorems.hex_75.hex_e7.Thm_GlobalTheory_T_uniform_limit_right_derivatives


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc GlobalTheory.CompanionTheory.PresSobA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresSobA
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
namespace GlobalTheory.CompanionTheory.PresSobA
theorem _root_.solution (hS : SobG) (g : ℕ → Mat n → V) (x : List (Bool × Fin n × Fin n) → Lp V 2 μ)
    (hg : ∀ k, ContDiffOn ℝ ∞ (g k) (GLs n)) (hm : ∀ k w, MemLp (fun y : G n => Rw w (g k) y.val) 2 μ)
    (hx : ∀ w, Tendsto (fun k => cls μ (Rw w (g k))) atTop (𝓝 (x w))) :
    ∃ f', Sob μ f' ∧ ∀ w, cls μ (Rw w f') = x w := by
  obtain ⟨Gf, hu, hc, hw⟩ := GlobalTheory.T.uniform_limit_right_derivatives n V g hg (GlobalTheory.T.sobolev_sequence_uniform_cauchy hS n μ V g x hg hm hx)
  have key : ∀ w, MemLp (fun y : G n => Rw w (Gf []) y.val) 2 μ ∧ cls μ (Rw w (Gf [])) = x w := by
    intro w
    refine GlobalTheory.T.l2_limit_eq_pointwise_limit_holds n μ V (fun k => Rw w (g k)) (Rw w (Gf [])) (x w) (fun k => hm k w) (hx w) ?_
    intro z hz
    rw [hw w z hz]
    exact (hu w).tendsto_at hz
  exact ⟨Gf [], ⟨hc, fun w => (key w).1⟩, fun w => (key w).2⟩
end GlobalTheory.CompanionTheory.PresSobA
