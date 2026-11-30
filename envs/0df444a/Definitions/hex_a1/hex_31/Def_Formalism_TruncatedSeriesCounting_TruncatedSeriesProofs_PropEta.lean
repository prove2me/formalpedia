-- Prove2me | Definitions.hex_a1.hex_31.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_PropEta
-- name    : Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_PropEta
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:13:14.84792+00:00
-- url     : https://prove2.me/theorems/a1315856-8696-47c1-b7a8-318c7448e4fe
-- title:
--   Prop Eta
-- statement:
--   Definitions and structural lemmas for Prop Eta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/PropEta.lean

import Definitions.hex_57.hex_79.Def_Formalism_TruncatedSeriesCounting_LemmaDetPoly
import Definitions.hex_8d.hex_c8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthQuotSmulRangeFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.NG Formalism.NG.QuotientPowerLengths Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Module IsDiscreteValuationRing
noncomputable section
universe u v w
namespace Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities.EtaCongruenceSeparation
section
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X : Type*} [Finite X]
  {T : Subalgebra O (X → O)} {V : Type*} [AddCommGroup V] [Module (FractionRing O) V]
  [Module O V] [IsScalarTower O (FractionRing O) V] [FiniteDimensional (FractionRing O) V]
  {act : T →+* Module.End (FractionRing O) V}
end
end Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities.EtaCongruenceSeparation
namespace Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities
end Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities


