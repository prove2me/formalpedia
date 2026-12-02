-- Prove2me | Definitions.hex_04.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RiemHaarOfChartDens
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_RiemHaarOfChartDens
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T18:09:40.143148+00:00
-- url     : https://prove2.me/theorems/0459fa49-bc4c-5f6d-963d-fb8eb31157bf
-- title:
--   Riem Haar Of Chart Dens
-- statement:
--   Definitions and structural lemmas for Riem Haar Of Chart Dens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/RiemHaarOfChartDens.lean

import Definitions.hex_8c.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_KGauge
import Theorems.hex_28.hex_ab.Thm_Formalism_HermitianLatticeCounting_Final_S7_conjInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.IwaMeasEx.Gauge.ZetaZeros
open MeasureTheory Topology Filter Set Metric
open scoped ENNReal NNReal Pointwise
open Formalism.MainNotions.S PI.IwaMeasEx.Gauge
section Ratio
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]
end Ratio
variable {n : ℕ} {ε : Fin n → Bool}
def haarH (H : Subgroup (Formalism.REAL.UJ ε)) (hc : IsClosed (H : Set (Formalism.REAL.UJ ε))) : Measure (Formalism.REAL.UJ ε) :=
  haveI : LocallyCompactSpace H := hc.locallyCompactSpace
  haveI : BorelSpace H := Subtype.borelSpace _
  (Measure.haar : Measure H).map Subtype.val
def ChartDens : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (H : Subgroup (Formalism.REAL.UJ ε)) (y : Formalism.REAL.UJ ε)
    (hc : IsClosed (H : Set (Formalism.REAL.UJ ε))),
    ∃ δ : ℝ, 0 < δ ∧ ∃ (j : lieSp (conjInv H y) → ℝ≥0∞) (c : ℝ≥0∞), c ≠ 0 ∧ c ≠ ⊤ ∧
      Tendsto j (𝓝 0) (𝓝 c) ∧
      ∀ T : Set (lieSp (conjInv H y)), MeasurableSet T → T ⊆ ball 0 δ →
        haarH H hc (expSetY H y T) = ∫⁻ x in T, j x
end PI.IwaMeasEx.Gauge.ZetaZeros
end


