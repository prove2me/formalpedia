-- Prove2me | Definitions.hex_bc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsAtFiniteNonempty
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsAtFiniteNonempty
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:46:18.658243+00:00
-- url     : https://prove2.me/theorems/bc28bdf6-d164-579f-b05a-3b143ed24193
-- title:
--   Ys At Finite Nonempty
-- statement:
--   Definitions and structural lemmas for Ys At Finite Nonempty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/YsAtFiniteNonempty.lean

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.HermitianLatticesTheory (localization₂)
namespace GlobalTheory.Mem.CosetFin
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end GlobalTheory.Mem.CosetFin


