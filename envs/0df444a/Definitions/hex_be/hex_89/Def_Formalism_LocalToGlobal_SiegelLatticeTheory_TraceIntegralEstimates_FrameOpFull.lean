-- Prove2me | Definitions.hex_be.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FrameOpFull
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FrameOpFull
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:32:37.134409+00:00
-- url     : https://prove2.me/theorems/be89b629-ab41-5761-8f77-24f47e0ef05f
-- title:
--   Frame Op Full
-- statement:
--   Definitions and structural lemmas for Frame Op Full, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/FrameOpFull.lean

import Definitions.hex_41.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_DdSPowLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Formalism.L2.S.Pv.ClassCounting
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.TermsAtPtFiniteW
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW PI.TermsAtPtFiniteW.FrameW Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.S.Pv.ClassCounting
end


