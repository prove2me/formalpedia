-- Prove2me | Definitions.hex_d9.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:07:26.811563+00:00
-- url     : https://prove2.me/theorems/d9d56d16-e683-52c2-97f3-ff53f83afceb
-- title:
--   Standard Polynomials
-- statement:
--   Definitions and structural lemmas for Standard Polynomials, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials.lean

import Definitions.hex_9c.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity
import Definitions.hex_d2.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestAssumptionsOfThreeInterfaces
import Definitions.hex_c3.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestTCore
import Definitions.hex_d2.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColTop
import Definitions.hex_74.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnPolynomialCovectorZero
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
open Formalism.MainNotions.G
def GrowthBoundInterfaceConditions : Prop := RestCols ∧ RestPre ∧ RestTCore
end Formalism.MainNotions.ColumnSystems.Pf


