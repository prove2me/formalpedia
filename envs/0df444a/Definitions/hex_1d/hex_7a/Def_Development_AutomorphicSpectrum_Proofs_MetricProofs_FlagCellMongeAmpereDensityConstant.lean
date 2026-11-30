-- Prove2me | Definitions.hex_1d.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCellMongeAmpereDensityConstant
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCellMongeAmpereDensityConstant
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:37:02.862357+00:00
-- url     : https://prove2.me/theorems/1d7a51a3-16b2-4a3c-afc8-1f0151c4622b
-- title:
--   Flag Cell Monge Ampere Density Constant
-- statement:
--   Definitions and structural lemmas for Flag Cell Monge Ampere Density Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCellMongeAmpereDensityConstant.lean

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_f8.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetComparableGramBoundStatement
import Definitions.hex_7a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramLogUnitaryTriangularInvarianceStatement
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
  ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.Cmp
variable {Ψ : Type} [Fintype Ψ] {N e : ℕ}
def stepFam (j : ℕ) (q : LowEnt Ψ N ≃ Fin e) (w : Fin e → Ψ × Fin N) (i : Fin e) (z : Fin e → ℂ) : ℝ :=
  stepPot N j (w i).2 (lowMat q z (w i).1)
def IsReAn (z₀ : Fin e → ℂ) (h : (Fin e → ℂ) → ℝ) : Prop :=
  ∃ G : (Fin e → ℂ) → ℂ, AnalyticAt ℂ G z₀ ∧ h =ᶠ[𝓝 z₀] fun z => (G z).re
end GlobalTheory.CompanionTheory.Ar.Cmp


