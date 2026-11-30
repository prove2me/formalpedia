-- Prove2me | solution 1 for PI.PhNormUnits.UnitaryGroupMassFormula.PAdicPowerSeriesCoefficients.constantCoeff_lift
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T08:37:34.952531+00:00
-- url     : https://prove2.me/submissions/b4ee8ee6-f93c-45ff-b196-ad3abec36306

import Mathlib
import Definitions.hex_41.hex_8d.Def_Formalism_PeriodIntegrals_PhNormUnits
import Definitions.hex_a7.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_Development
import Definitions.hex_99.hex_73.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTerBis
import Definitions.hex_a7.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSeriesNormUnits_NormUnitsSubstitution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Filter Topology
open PI PI.PhNormUnits PI.PhNormUnits.UnitaryGroupMassFormula
open PI.PhNormUnits
open PI.PhNormUnits.UnitaryGroupMassFormula.PAdicPowerSeriesCoefficients
variable {p : ℕ} [Fact p.Prime]
namespace PI.PhNormUnits.UnitaryGroupMassFormula.PAdicPowerSeriesCoefficients
theorem _root_.solution {σ : Type*} (G : MvPowerSeries σ (intRing p)) :
    ((MvPowerSeries.constantCoeff G : intRing p) : ℂ_[p]) =
      MvPowerSeries.constantCoeff (MvPowerSeries.map (intRing p).subtype G) := by
  rw [MvPowerSeries.constantCoeff_map]
  rfl
end PI.PhNormUnits.UnitaryGroupMassFormula.PAdicPowerSeriesCoefficients
