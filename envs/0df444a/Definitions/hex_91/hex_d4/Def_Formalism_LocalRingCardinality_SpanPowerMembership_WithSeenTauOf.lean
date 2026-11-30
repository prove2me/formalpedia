-- Prove2me | Definitions.hex_91.hex_d4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_WithSeenTauOf
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_WithSeenTauOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:50:58.346031+00:00
-- url     : https://prove2.me/theorems/91d4c62c-38fc-5821-8fcc-4ddc5476c6ff
-- title:
--   With Seen Tau Of
-- statement:
--   Definitions and structural lemmas for With Seen Tau Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/WithSeenTauOf.lean

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.Examples₂
def withSeen (D : D7) (seen : D.what₂.Word → D.what₂.places.Pl → Bool)
    (tau : ∀ u, D.what₂.places.Pl → ((D.mem u).A.vT ≃ D.what₂.Tau)) : D7 :=
  { D with
    fm := fun u => { D.fm u with seenP := seen u, tauOf := tau u }
    eMu_isom := D.eMu_isom
    nuIn := D.nuIn
    nuIn_inj := D.nuIn_inj
    nuIn_range := D.nuIn_range
    nuIn_jN := D.nuIn_jN
    nuIn_norm := D.nuIn_norm
    s_Cu_isom := D.s_Cu_isom }
end Formalism.BasicNotions.Examples₂


