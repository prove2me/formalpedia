-- Prove2me | Definitions.hex_68.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionMetricObjects
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionMetricObjects
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:42:38.830192+00:00
-- url     : https://prove2.me/theorems/6840f637-1b71-54fb-a1d7-b3ef6456ad72
-- title:
--   Resolution Metric Objects
-- statement:
--   Definitions and structural lemmas for Resolution Metric Objects, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResolutionMetricObjects.lean

import Mathlib
import Definitions.hex_ee.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDefectMetricChange
import Definitions.hex_55.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsBergDensity
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
def resCGram (d : HSMDatum D Ω κ) (n : ℕ) {r : ℕ} (b : Fin r → MvPolynomial (Ix κ) ℚ) :
    Matrix (Fin r) (Fin r) ℂ :=
  fun k l => ∫ y, pairVal d.m n (b k) (b l) (resPt d y) ∂d.dV
open Classical in

def resCChi (d : HSMDatum D Ω κ) (n : ℕ) : ℝ :=
  if h : ∃ p : (Σ r : ℕ, Fin r → MvPolynomial (Ix κ) ℚ), IsSecBasis d.x n p.2 then
    -(1 / 2) * Real.log (resCGram d n h.choose.2).det.re
  else 0
def resPot (d : HSMDatum D Ω κ) (m : ConeMetric ℂ (Ix κ)) : LocPot d.R.X where
  U := d.R.U
  isOpen_U := d.R.isOpen_U
  mem_U := d.R.mem_U
  φ x y := Real.log (m.ρ (d.R.lift x y))
def resMetricInt (d : HSMDatum D Ω κ) (m₁ : ConeMetric ℂ (Ix κ)) : ℝ :=
  ∫ t in (0 : ℝ)..1, mInt d.R.A (fun _ => resPot d (interp d.m m₁ t)) fun y => logRatio d.m m₁ (resPt d y)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


