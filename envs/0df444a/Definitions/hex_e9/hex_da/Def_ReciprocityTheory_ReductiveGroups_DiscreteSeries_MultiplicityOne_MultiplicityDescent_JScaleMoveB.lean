-- Prove2me | Definitions.hex_e9.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_JScaleMoveB
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_JScaleMoveB
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:59:07.781899+00:00
-- url     : https://prove2.me/theorems/e9da72b2-4db9-4f24-b264-564d3f6c0f68
-- title:
--   JScale Move B
-- statement:
--   Definitions and structural lemmas for JScale Move B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MultiplicityDescent/JScaleMoveB.lean

import Definitions.hex_f9.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_BesselIsometryScalar
import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.Down.ScaleMoveB
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
section sm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end sm
end ReciprocityTheory.ChartRestriction.DS.Mult1.Down.ScaleMoveB


