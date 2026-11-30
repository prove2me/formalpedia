-- Prove2me | Definitions.hex_18.hex_2b.Def_Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_PropLocGKOf
-- name    : Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_PropLocGKOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T18:53:02.47004+00:00
-- url     : https://prove2.me/theorems/182b04b2-d6ae-5082-8a53-83005894bfd9
-- title:
--   Prop Loc GKOf
-- statement:
--   Definitions and structural lemmas for Prop Loc GKOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CupProductVanishing/CupProductProofs/PropLocGKOf.lean

import Definitions.hex_d3.hex_57.Def_Formalism_WachLatticeTwists_CupProductVanishing_Statement
import Definitions.hex_6d.hex_dd.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_PropLocContBK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG (KO annih)
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.JT
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc)
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.T2
end Formalism.RepresentationBoundsCohomology.T2


