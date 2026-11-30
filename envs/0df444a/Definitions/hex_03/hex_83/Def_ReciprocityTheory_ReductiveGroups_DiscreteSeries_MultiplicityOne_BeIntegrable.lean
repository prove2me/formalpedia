-- Prove2me | Definitions.hex_03.hex_83.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BeIntegrable
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BeIntegrable
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:03:07.154137+00:00
-- url     : https://prove2.me/theorems/03838faa-1e86-54b9-8d3f-811772560863
-- title:
--   Be Integrable
-- statement:
--   Definitions and structural lemmas for Be Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/BeIntegrable.lean

import Definitions.hex_3f.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_TranslateIntegrable
import Definitions.hex_91.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JRepro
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
open scoped ENNReal InnerProductSpace Topology
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
end ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit


