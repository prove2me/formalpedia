-- Prove2me | Definitions.hex_1f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HarishChandraParameterFormula
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HarishChandraParameterFormula
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T07:49:29.87018+00:00
-- url     : https://prove2.me/theorems/1f600669-13fa-507a-be81-26435fa9f1e0
-- title:
--   Harish Chandra Parameter Formula
-- statement:
--   Definitions and structural lemmas for Harish Chandra Parameter Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HarishChandraParameterFormula.lean

import Mathlib
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
namespace GlobalTheory.Mem
def hcStdU (k Del : ℕ) (uF uL : ℤ) (c : Fin (k - 2) → Bool) (i : ℕ) : ℚ :=
  if i = 0 then (uF : ℚ) + 1 / 2
  else if h : i - 1 < k - 2 then
    ((k - 2 - (i - 1) : ℕ) : ℚ) * (4 * (Del : ℚ)) - 1 / 2 - (if c ⟨i - 1, h⟩ then (Del : ℚ) else 0)
  else (uL : ℚ) + 1 / 2
end GlobalTheory.Mem


