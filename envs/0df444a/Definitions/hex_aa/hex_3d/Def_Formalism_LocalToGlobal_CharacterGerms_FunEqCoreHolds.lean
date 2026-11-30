-- Prove2me | Definitions.hex_aa.hex_3d.Def_Formalism_LocalToGlobal_CharacterGerms_FunEqCoreHolds
-- name    : Formalism_LocalToGlobal_CharacterGerms_FunEqCoreHolds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:52:46.673875+00:00
-- url     : https://prove2.me/theorems/aa3df416-b09b-521d-9fd3-de0afe1c1639
-- title:
--   Fun Eq Core Holds
-- statement:
--   Definitions and structural lemmas for Fun Eq Core Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/FunEqCoreHolds.lean

import Definitions.hex_39.hex_a2.Def_Formalism_LocalToGlobal_CharacterGerms_IteratePderivTripleMultiplication
import Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
end Formalism.L2.FormalSeriesBounds.FunEq
namespace Formalism.L2.FormalSeriesBounds
open FunEq MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
end Formalism.L2.FormalSeriesBounds


