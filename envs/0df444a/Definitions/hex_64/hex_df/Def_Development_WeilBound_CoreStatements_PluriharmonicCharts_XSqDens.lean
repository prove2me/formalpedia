-- Prove2me | Definitions.hex_64.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDens
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDens
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:51:28.958132+00:00
-- url     : https://prove2.me/theorems/64df27f0-310a-5c03-8c47-c5573d5d04ac
-- title:
--   XSq Dens
-- statement:
--   Definitions and structural lemmas for XSq Dens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqDens.lean

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
namespace PositivityTheory.Xgp.sq_dens
open scoped ComplexOrder ContDiff
def PH {D : ℕ} (z : Fin D → ℂ) (f g : (Fin D → ℂ) → ℝ) : Prop :=
  ∃ H : (Fin D → ℂ) → ℂ, AnalyticAt ℂ H z ∧ ∀ᶠ w in 𝓝 z, f w = g w + (H w).re
namespace PH
variable {D : ℕ} {z : Fin D → ℂ}
end PH
def lin {D D' : ℕ} (τ : Fin D' → Fin D) (z : Fin D → ℂ) : Fin D' → ℂ := fun j => z (τ j)
section Sq
variable {d : ℕ} {σ : Type} [Fintype σ] {SY : AnSys (d + 1) σ} {a₀ : σ} {ε : σ → ℤ} (Q : AnSq SY a₀ ε)
def τ0 (d : ℕ) : Fin (d + 1) → Fin (d + 2) := Fin.cons 0 (fun m : Fin d => m.succ.succ)
end Sq
end PositivityTheory.Xgp.sq_dens


