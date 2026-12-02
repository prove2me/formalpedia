-- Prove2me | Definitions.hex_a2.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LowerBoundInitialMultiplicity
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LowerBoundInitialMultiplicity
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T12:20:31.201237+00:00
-- url     : https://prove2.me/theorems/a2c69af7-a6a7-56a6-bdfb-43e9f84910ce
-- title:
--   Lower Bound Initial Multiplicity
-- statement:
--   Definitions and structural lemmas for Lower Bound Initial Multiplicity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/LowerBoundInitialMultiplicity.lean

import Definitions.hex_5a.hex_03.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_UTopVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
section N0
variable (hS : SegFacts C0 CE1 CE2 X)
include hS
end N0
end Formalism.MainNotions.G.SymmetricFormBlocks
end


