-- Prove2me | Definitions.hex_41.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModN
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModN
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:37:39.577039+00:00
-- url     : https://prove2.me/theorems/4187d093-1e2f-4e63-bba7-78329cf4a0e4
-- title:
--   Norm Equation Mod N
-- statement:
--   Definitions and structural lemmas for Norm Equation Mod N, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormEquationModN.lean

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.NormSurjMod
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.NormSurjMod


