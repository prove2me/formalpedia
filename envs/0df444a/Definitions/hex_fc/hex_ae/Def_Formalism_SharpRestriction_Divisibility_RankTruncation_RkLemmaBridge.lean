-- Prove2me | Definitions.hex_fc.hex_ae.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_RkLemmaBridge
-- name    : Formalism_SharpRestriction_Divisibility_RankTruncation_RkLemmaBridge
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:38:38.976539+00:00
-- url     : https://prove2.me/theorems/fcaef518-6c7f-5cc4-8f42-68dd32add2fa
-- title:
--   Rk Lemma Bridge
-- statement:
--   Definitions and structural lemmas for Rk Lemma Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/RankTruncation/RkLemmaBridge.lean

import Mathlib
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3a.hex_5b.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_RkLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ConditionalKappaBounds.Rk
open Formalism.BasicNotions Formalism.MainNotions
def DPle (D : D7) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch) : Prop :=
  ∀ d (i : Fin 2) (Z : (X.P6.loc d (D.host.g i)).Mdl) (y : (X.P6.loc d (D.host.g i)).Pt Z),
    (X.P6.loc d (D.host.g i)).dP y ≤ 2 * D.R.f * D.R.m
end ConditionalKappaBounds.Rk


