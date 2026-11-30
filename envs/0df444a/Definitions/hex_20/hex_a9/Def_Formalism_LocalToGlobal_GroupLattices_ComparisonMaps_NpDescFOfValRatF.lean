-- Prove2me | Definitions.hex_20.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NpDescFOfValRatF
-- name    : Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NpDescFOfValRatF
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:24:17.244351+00:00
-- url     : https://prove2.me/theorems/20a9c31b-fa10-51c5-a995-3c0c0e37ff45
-- title:
--   Np Desc FOf Val Rat F
-- statement:
--   Definitions and structural lemmas for Np Desc FOf Val Rat F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/NpDescFOfValRatF.lean

import Definitions.hex_ad.hex_b9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NpDescOfValRat
import Definitions.hex_bf.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_TiedRec
import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.L2.G.Cmp
open Formalism.MainNotions Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
def ValRatF {eps : ℝ} (Fm : FamP eps) : Prop :=
  Ev Fm fun x i => ∀ hx : Fm.x1 < x, ValRat (Fm.ex x hx i).cmp
end Formalism.L2.G.Cmp


