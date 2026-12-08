-- Prove2me | Definitions.hex_cf.hex_e8.Def_Noba2018_Periodic_classicalFrozenPaid
-- name    : Noba2018_Periodic_classicalFrozenPaid
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-08T20:39:17.252718+00:00
-- url     : https://prove2.me/theorems/cfe888d4-212b-54df-ba25-5015eee9d948
-- title:
--   Frozen accumulated classical dividends at a finite stopped horizon
-- statement:
--   Freeze the payable dividend mass at the stopped horizon, retaining the admissible initial atom and excluding a positive ruin payment atom.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for the stopped verification budget.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- The actual accumulated payable mass, frozen at a finite closed stopped
horizon. At positive ruin this excludes the payment right atom. At zero it
includes the admissible initial atom, even if ruin is immediate. -/
noncomputable def classicalFrozenPaid (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) (θ t : ℝ≥0) : ℝ :=
  if t < θ then rightLimit D t ω
  else if θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω then rightLimit D θ ω
  else D θ ω


