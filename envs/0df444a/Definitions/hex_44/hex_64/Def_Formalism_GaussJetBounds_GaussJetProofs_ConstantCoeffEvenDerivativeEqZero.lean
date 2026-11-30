-- Prove2me | Definitions.hex_44.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
-- name    : Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T21:30:41.973887+00:00
-- url     : https://prove2.me/theorems/4464ca34-c382-48b9-bc7c-a0c95b1c86d9
-- title:
--   Constant Coeff Even Derivative Eq Zero
-- statement:
--   Definitions and structural lemmas for Constant Coeff Even Derivative Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/ConstantCoeffEvenDerivativeEqZero.lean

import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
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
universe u
namespace Formalism.DworkPowerSeriesWeights
open Formalism.IncomingBounds MvPowerSeries
end Formalism.DworkPowerSeriesWeights


