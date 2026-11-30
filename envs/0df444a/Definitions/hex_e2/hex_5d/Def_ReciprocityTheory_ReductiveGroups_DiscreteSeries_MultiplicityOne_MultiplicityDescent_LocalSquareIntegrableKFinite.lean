-- Prove2me | Definitions.hex_e2.hex_5d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_LocalSquareIntegrableKFinite
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_LocalSquareIntegrableKFinite
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:14:00.914792+00:00
-- url     : https://prove2.me/theorems/e25d0f64-24b0-44c6-882a-0ca94329474e
-- title:
--   Local Square Integrable KFinite
-- statement:
--   Definitions and structural lemmas for Local Square Integrable KFinite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MultiplicityDescent/LocalSquareIntegrableKFinite.lean

import Definitions.hex_03.hex_83.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BeIntegrable
import Definitions.hex_cf.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_JToSetting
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
open scoped InnerProductSpace ENNReal NNReal
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.Down
open ReciprocityTheory.ChartRestriction.DS.Mult1 Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
  ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
variable {k r : ℕ}
section twist
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mat k r → (H →L[ℂ] H)} {t : Mat k r}
end twist
end ReciprocityTheory.ChartRestriction.DS.Mult1.Down


