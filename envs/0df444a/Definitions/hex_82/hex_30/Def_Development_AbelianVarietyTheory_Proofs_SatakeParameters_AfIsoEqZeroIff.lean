-- Prove2me | Definitions.hex_82.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AfIsoEqZeroIff
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_AfIsoEqZeroIff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T19:13:20.008903+00:00
-- url     : https://prove2.me/theorems/8230ed11-a6b5-51ca-b624-091f432c5d25
-- title:
--   Af Iso Eq Zero Iff
-- statement:
--   Definitions and structural lemmas for Af Iso Eq Zero Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AfIsoEqZeroIff.lean

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.AfeLocTr
open HeightOneSpectrum
def IsIntAd {E : Type} [Field E] [NumberField E] (z : FiniteAdeleRing (𝓞 E) E) : Prop :=
  ∀ Q : HeightOneSpectrum (𝓞 E), Valued.v (z Q) ≤ 1
end GlobalTheory.AfeLocTr
namespace GlobalTheory.AfeLocTr
open HeightOneSpectrum
end GlobalTheory.AfeLocTr


