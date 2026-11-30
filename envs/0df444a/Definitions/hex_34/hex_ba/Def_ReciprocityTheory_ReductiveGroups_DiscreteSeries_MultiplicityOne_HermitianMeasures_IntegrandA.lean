-- Prove2me | Definitions.hex_34.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_IntegrandA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_IntegrandA
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:56:31.320325+00:00
-- url     : https://prove2.me/theorems/34bae363-8e8b-505e-9783-14d4cff029aa
-- title:
--   Integrand A
-- statement:
--   Definitions and structural lemmas for Integrand A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/IntegrandA.lean

import Definitions.hex_08.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_PsiGen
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
open scoped ENNReal NNReal InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
section frob
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
end frob
end ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A


