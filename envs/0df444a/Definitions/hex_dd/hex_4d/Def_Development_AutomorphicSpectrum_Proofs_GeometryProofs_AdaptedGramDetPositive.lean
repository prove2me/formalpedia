-- Prove2me | Definitions.hex_dd.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedGramDetPositive
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedGramDetPositive
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:28:56.789153+00:00
-- url     : https://prove2.me/theorems/dd4dd0f8-e71a-58ff-b2a8-d8dbac4be3de
-- title:
--   Adapted Gram Det Positive
-- statement:
--   Definitions and structural lemmas for Adapted Gram Det Positive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AdaptedGramDetPositive.lean

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_c9.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramDetNeZeroOfIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Adapted
section Field
variable {k V O : Type} [Field k] [AddCommGroup V] [Module k V] [CommRing O]
end Field
section Main
variable {E L Ψ : Type} [Field E] [NumberField E] [Field L] [NumberField L] {V : Type} [AddCommGroup V] [Module L V]
  [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V]
end Main
end GlobalTheory.CompanionTheory.Ar.Cusp.Adapted
namespace GlobalTheory.CompanionTheory.Ar.Cusp
end GlobalTheory.CompanionTheory.Ar.Cusp


