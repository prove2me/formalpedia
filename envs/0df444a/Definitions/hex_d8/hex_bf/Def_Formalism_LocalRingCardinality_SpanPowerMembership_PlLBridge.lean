-- Prove2me | Definitions.hex_d8.hex_bf.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlLBridge
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_PlLBridge
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:41:07.221939+00:00
-- url     : https://prove2.me/theorems/d8bfc259-48b0-5676-bd3c-b4f9efc7ac58
-- title:
--   Pl LBridge
-- statement:
--   Definitions and structural lemmas for Pl LBridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/PlLBridge.lean

import Definitions.hex_4b.hex_58.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.Examples₂.PlOver
open NumberField IsDedekindDomain
variable (D : D7)
def plLEquiv (p : ℕ) [Fact p.Prime] :
    {v : HeightOneSpectrum (𝓞 D.what₂.LL) // ((p : ℕ) : 𝓞 D.what₂.LL) ∈ v.asIdeal} ≃
      {w : D.what₂.places.Pl // D.what₂.places.resChar w = p} :=
  (D.plEq.subtypeEquiv (fun w => resChar_eq_iff D p w)).symm
end Formalism.BasicNotions.Examples₂.PlOver


