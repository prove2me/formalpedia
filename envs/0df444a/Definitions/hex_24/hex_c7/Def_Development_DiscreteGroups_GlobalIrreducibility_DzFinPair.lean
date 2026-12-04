-- Prove2me | Definitions.hex_24.hex_c7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFinPair
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzFinPair
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:36:12.513515+00:00
-- url     : https://prove2.me/theorems/24c74c6e-f984-5ae9-809d-5d9e012679ab
-- title:
--   Dz Fin Pair
-- statement:
--   Definitions and structural lemmas for Dz Fin Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFinPair.lean

import Mathlib
import Definitions.hex_56.hex_ae.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFpSum
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker
namespace DiscreteGroups.sglob.DzType
end DiscreteGroups.sglob.DzType


