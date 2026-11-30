-- Prove2me | Definitions.hex_e4.hex_bd.Def_Formalism_SharpRestriction_SmoothDesignExistence_EvSplit
-- name    : Formalism_SharpRestriction_SmoothDesignExistence_EvSplit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:31:59.338061+00:00
-- url     : https://prove2.me/theorems/e4bd82fa-a754-4322-93c2-20a9bfa1e8a0
-- title:
--   Ev Split
-- statement:
--   Definitions and structural lemmas for Ev Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/EvSplit.lean

import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.Pk
open Formalism.BasicNotions
def EvL {eps : ℝ} (Fm : FamP eps) (P : ∀ x, Fm.x1 < x → Fm.Ix x → Prop) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x), P x hx i
end Formalism.MainNotions.Pk
end


