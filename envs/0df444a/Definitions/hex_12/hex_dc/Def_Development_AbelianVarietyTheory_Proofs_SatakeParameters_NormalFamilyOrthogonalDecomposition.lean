-- Prove2me | Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:15:19.010101+00:00
-- url     : https://prove2.me/theorems/12dce523-cd8f-5632-a5db-66de45416bde
-- title:
--   Normal Family Orthogonal Decomposition
-- statement:
--   Definitions and structural lemmas for Normal Family Orthogonal Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormalFamilyOrthogonalDecomposition.lean

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
namespace GlobalTheory
namespace NormalFamily
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
end NormalFamily
end GlobalTheory


