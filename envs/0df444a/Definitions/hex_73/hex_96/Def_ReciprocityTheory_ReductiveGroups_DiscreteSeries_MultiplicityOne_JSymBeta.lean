-- Prove2me | Definitions.hex_73.hex_96.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSymBeta
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSymBeta
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:58:58.559623+00:00
-- url     : https://prove2.me/theorems/739666c9-f3f9-5d4e-8036-aa0f623482db
-- title:
--   JSym Beta
-- statement:
--   Definitions and structural lemmas for JSym Beta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JSymBeta.lean

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_5b.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UuInv
import Definitions.hex_43.hex_cd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSymBetaA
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
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
end ReciprocityTheory.ChartRestriction.DS.Mult1


