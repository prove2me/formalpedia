-- Prove2me | Definitions.hex_67.hex_26.Def_Formalism_GaussJetBounds_GaussJetProofs_WeightsAddOverOrbits
-- name    : Formalism_GaussJetBounds_GaussJetProofs_WeightsAddOverOrbits
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T20:44:37.489958+00:00
-- url     : https://prove2.me/theorems/67262cd7-85af-4ba9-8547-d2606943f063
-- title:
--   Weights Add Over Orbits
-- statement:
--   Definitions and structural lemmas for Weights Add Over Orbits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/WeightsAddOverOrbits.lean

import Definitions.hex_31.hex_18.Def_Formalism_GaussJetBounds_GaussJetProofs_NormNatCastEqPowPadicValNat
import Definitions.hex_ba.hex_d3.Def_Formalism_GaussJetBounds_GaussJetProofs_SubstitutionWeightBound
import Definitions.hex_73.hex_8a.Def_Formalism_IncomingBounds_WeightIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u v w
namespace Formalism.DworkPowerSeriesWeights
open Formalism.IncomingBounds
end Formalism.DworkPowerSeriesWeights


