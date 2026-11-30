-- Prove2me | Definitions.hex_69.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_TheoremMOf
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_TheoremMOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:29:59.181327+00:00
-- url     : https://prove2.me/theorems/69e0c608-aeb6-54aa-8d42-7efeefd9f493
-- title:
--   Theorem MOf
-- statement:
--   Definitions and structural lemmas for Theorem MOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/TheoremMOf.lean

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_da.hex_ea.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BesselMultiplicityOneL2
import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_bf.hex_cb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SepMinors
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
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 TopH
end ReciprocityTheory.ChartRestriction.DS.Mult1


