-- Prove2me | Definitions.hex_8f.hex_47.Def_Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_Clause4GK
-- name    : Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_Clause4GK
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T19:54:37.995215+00:00
-- url     : https://prove2.me/theorems/8f4759d5-bac9-59aa-899a-056dc42d701d
-- title:
--   Clause4 GK
-- statement:
--   Definitions and structural lemmas for Clause4 GK, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CupProductVanishing/CupProductProofs/Clause4GK.lean

import Definitions.hex_18.hex_2b.Def_Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_PropLocGKOf
import Definitions.hex_05.hex_64.Def_Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_H2MapInjectiveStatement
import Definitions.hex_95.hex_8e.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatClose
import Definitions.hex_5e.hex_b8.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatInv
import Definitions.hex_34.hex_a5.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatIso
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
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc IsFGTop NatInv)
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.T2
end Formalism.RepresentationBoundsCohomology.T2


