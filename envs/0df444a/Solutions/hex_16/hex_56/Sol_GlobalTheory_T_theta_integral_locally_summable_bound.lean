-- Prove2me | solution 1 for GlobalTheory.T.theta_integral_locally_summable_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:47:33.439025+00:00
-- url     : https://prove2.me/submissions/8cd8fc78-0d76-4d63-ac8f-19c26d81b515

import Mathlib
import Definitions.hex_79.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralLocallySummableBound
import Definitions.hex_46.hex_29.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_BigCellDefs
import Definitions.hex_69.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaIntegralLocallySummableBoundStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_5a.hex_36.Thm_GlobalTheory_CompanionTheory_JtUnif_jt_unif
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (r : ℕ) (V : HSp D) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (μ : Measure (Mx D V.rank r)) (φ : Mx D V.rank r → ℂ), 2 * r < V.rank → IsCharAF D.host.F ψ → IsInfFam θ → (∃ 𝓕, IsCovolOne (ratMx D V.rank r) μ 𝓕) → φ ∈ schwartzA θ V.rank r → ∀ K : Set (hermA D r), IsCompact K → ∃ u : ratHerm D r → ℝ, Summable u ∧ ∀ c : ratHerm D r, ∀ b ∈ K, ‖Jt ψ V μ φ (b + c.1)‖ ≤ u c := by
  first | exact @GlobalTheory.CompanionTheory.JtUnif.jt_unif | exact GlobalTheory.CompanionTheory.JtUnif.jt_unif | (intros; apply GlobalTheory.CompanionTheory.JtUnif.jt_unif <;> assumption)
end _root_.GlobalTheory.T
