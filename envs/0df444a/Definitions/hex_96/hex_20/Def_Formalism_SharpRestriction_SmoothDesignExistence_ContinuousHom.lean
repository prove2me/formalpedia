-- Prove2me | Definitions.hex_96.hex_20.Def_Formalism_SharpRestriction_SmoothDesignExistence_ContinuousHom
-- name    : Formalism_SharpRestriction_SmoothDesignExistence_ContinuousHom
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T18:05:11.224077+00:00
-- url     : https://prove2.me/theorems/96202dea-dc51-5a87-8f46-66d9726ce7f0
-- title:
--   Continuous Hom
-- statement:
--   Definitions and structural lemmas for Continuous Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/SmoothDesignExistence/ContinuousHom.lean

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
def FontAll (D : D7) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l), TruncatedSeriesCountingIdentities.FontaineAt ((D.loc l).PD K) ↥LL.1 ↥(Loc.OL LL)
end Formalism.MainNotions.Pk
end


