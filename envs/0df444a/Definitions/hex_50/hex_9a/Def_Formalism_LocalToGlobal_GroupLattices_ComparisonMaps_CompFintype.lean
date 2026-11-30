-- Prove2me | Definitions.hex_50.hex_9a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CompFintype
-- name    : Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CompFintype
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:06:00.387268+00:00
-- url     : https://prove2.me/theorems/509a5d15-581c-5fd9-b281-b432f3d0098b
-- title:
--   Comp Fintype
-- statement:
--   Definitions and structural lemmas for Comp Fintype, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/CompFintype.lean

import Definitions.hex_f7.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValUniqOf
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G.Cmp
open Formalism.MainNotions.G
variable {p : ℕ} {G : GAtP p} {Fl : Fills G}
instance compFintype (Lv : Levels Fl) : ∀ j, Fintype (Lv.comp j)
  | 0 => G.finComp
  | j + 1 => Lv.finS j
abbrev gatJ (Lv : Levels Fl) (j : ℕ) : GAtP p where
  O := G.O
  Kf := G.Kf
  P := Fl.Pj j
  comp := Lv.comp j
  finComp := compFintype Lv j
  lev := Lv.lev j
  e := G.e
end Formalism.L2.G.Cmp
end


