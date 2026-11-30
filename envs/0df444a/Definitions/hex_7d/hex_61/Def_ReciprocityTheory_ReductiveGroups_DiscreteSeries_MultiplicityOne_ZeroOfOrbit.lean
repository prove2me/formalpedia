-- Prove2me | Definitions.hex_7d.hex_61.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_ZeroOfOrbit
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_ZeroOfOrbit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:47:31.333094+00:00
-- url     : https://prove2.me/theorems/7d61fec7-9b03-43fb-bb09-a62590e92fa9
-- title:
--   Zero Of Orbit
-- statement:
--   Definitions and structural lemmas for Zero Of Orbit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/ZeroOfOrbit.lean

import Definitions.hex_e2.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_WeightedL1OfL2
import Definitions.hex_08.hex_26.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_PhiIntegrable
import Definitions.hex_46.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSchurG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
def wr (y : Mt k r) : ℝ := gN (Matrix.of y : Mat k r) ^ (-(2 * AB k r))
end ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit


