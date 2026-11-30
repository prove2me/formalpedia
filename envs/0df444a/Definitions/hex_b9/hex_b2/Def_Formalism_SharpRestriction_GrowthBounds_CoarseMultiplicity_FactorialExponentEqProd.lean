-- Prove2me | Definitions.hex_b9.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FactorialExponentEqProd
-- name    : Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FactorialExponentEqProd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:40:57.779786+00:00
-- url     : https://prove2.me/theorems/b9b2bbd4-d48d-5fad-b204-83a19eea07bf
-- title:
--   Factorial Exponent Eq Prod
-- statement:
--   Definitions and structural lemmas for Factorial Exponent Eq Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/FactorialExponentEqProd.lean

import Definitions.hex_33.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FTDefs
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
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
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
end Formalism.MainNotions.ColumnSystems.Pf


