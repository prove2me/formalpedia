-- Prove2me | Definitions.hex_bd.hex_49.Def_Formalism_PeriodIntegrals_SplitRow
-- name    : Formalism_PeriodIntegrals_SplitRow
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:25:59.835919+00:00
-- url     : https://prove2.me/theorems/bd493cd3-f98b-5b40-a8b2-7b79fa27d422
-- title:
--   Split Row
-- statement:
--   Definitions and structural lemmas for Split Row, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/SplitRow.lean

import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI.SplitRow
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def SplitRow : Prop :=
  ∀ (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (Λ : Submodule (𝓞 D.host.E) (VS D).V),
    IsRowLat D F0 Λ → Formalism.L2.SG.Saturated.IsSplitRow D F0 Λ
end PI.SplitRow


