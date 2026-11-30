-- Prove2me | Definitions.hex_7f.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFCoarse
-- name    : Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFCoarse
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:34:13.112538+00:00
-- url     : https://prove2.me/theorems/7fc930ad-cdcb-50b1-9d81-89290941297e
-- title:
--   BFCoarse
-- statement:
--   Definitions and structural lemmas for BFCoarse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/BFCoarse.lean

import Definitions.hex_eb.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFTrueDeg
import Definitions.hex_44.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Kummer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
section
variable (C0 CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] (j : Fin (numSeg X.TT))
end
end Formalism.MainNotions.ColumnSystems.Pf


