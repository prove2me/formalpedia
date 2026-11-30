-- Prove2me | Definitions.hex_3e.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_SquareIntegrableSiegelDomain
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_SquareIntegrableSiegelDomain
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:20:01.505177+00:00
-- url     : https://prove2.me/theorems/3e3e3b65-a0b1-5348-8557-c6ff38bad965
-- title:
--   Square Integrable Siegel Domain
-- statement:
--   Definitions and structural lemmas for Square Integrable Siegel Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/SquareIntegrableSiegelDomain.lean

import Definitions.hex_66.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_BesselIntegralSquareIntegrable
import Definitions.hex_db.hex_75.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_MuSHaar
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
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.HpkMatrixVectorIdentities
open Formalism.QuantumDeterminants
section frob
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
end frob
section hpk
end hpk
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.HpkMatrixVectorIdentities


