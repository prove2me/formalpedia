-- Prove2me | Definitions.hex_05.hex_64.Def_Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_H2MapInjectiveStatement
-- name    : Formalism_WachLatticeTwists_CupProductVanishing_CupProductProofs_H2MapInjectiveStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T18:37:27.879827+00:00
-- url     : https://prove2.me/theorems/05647867-9255-41fa-94ae-391b289338e8
-- title:
--   H2 Map Injective Statement
-- statement:
--   Definitions and structural lemmas for H2 Map Injective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CupProductVanishing/CupProductProofs/H2MapInjectiveStatement.lean

import Definitions.hex_cd.hex_65.Def_Formalism_WachLatticeTwists_CupProductVanishing_H2MapInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism.NG
open Formalism.RepresentationBoundsCohomology.BR
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (GK PadicCoeff FracTop IsCyc IsFGTop NatInv)
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.T2
end Formalism.RepresentationBoundsCohomology.T2


