-- Prove2me | Definitions.hex_af.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_TraceProjectionIsInvProj
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_TraceProjectionIsInvProj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:04:42.999443+00:00
-- url     : https://prove2.me/theorems/af478869-05de-5a0b-a390-e3471607c78e
-- title:
--   Trace Projection Is Inv Proj
-- statement:
--   Definitions and structural lemmas for Trace Projection Is Inv Proj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/TraceProjectionIsInvProj.lean

import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
attribute [local instance 100] LieRing.ofAssociativeRing
section hw
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
def traceInvariantProjection (O : Type*) [CommRing O] [IsDomain O] (V : Type*) [AddCommGroup V] [Module (KK O) V] :
    Module.End (KK O) (Module.End (KK O) V) :=
  (LinearMap.trace (KK O) V).smulRight (((Module.finrank (KK O) V : KK O)⁻¹) • (1 : Module.End (KK O) V))
end hw
end Formalism.MainNotions.G.GLWeightTheory


