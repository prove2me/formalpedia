-- Prove2me | Definitions.hex_6c.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives
-- name    : Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T04:02:30.045906+00:00
-- url     : https://prove2.me/theorems/6c9eaca2-765b-5874-bb46-457cf127dfef
-- title:
--   Exponential Partial Derivatives
-- statement:
--   Definitions and structural lemmas for Exponential Partial Derivatives, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ExponentialPartialDerivatives.lean

import Definitions.hex_d9.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_UnshiftEvalEqSubstRawUnit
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
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace CEqGen
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq RowTiePCEqSum RowTiePCEqDer ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)
def colU (col : Fin 2) : RawChart C d (fun _ => I0) (Fin dd) :=
  rawU Y d (fun g c i => (Y.rawSelf p).u g c (col, i))
end CEqGen
end Formalism.L2.FormalSeriesBounds


