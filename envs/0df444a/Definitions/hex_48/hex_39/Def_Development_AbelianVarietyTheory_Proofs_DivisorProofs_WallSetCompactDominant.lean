-- Prove2me | Definitions.hex_48.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSetCompactDominant
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:24:29.902864+00:00
-- url     : https://prove2.me/theorems/4839b19e-01f0-4cf9-8daf-42a4874d1ce6
-- title:
--   Wall Set Compact Dominant
-- statement:
--   Definitions and structural lemmas for Wall Set Compact Dominant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSetCompactDominant.lean

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly
variable {ι : Type} {N : ℕ}
end GlobalTheory.FlagPoly


