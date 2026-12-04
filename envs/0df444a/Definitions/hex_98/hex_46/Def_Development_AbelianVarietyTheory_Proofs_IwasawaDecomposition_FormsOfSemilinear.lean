-- Prove2me | Definitions.hex_98.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsOfSemilinear
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsOfSemilinear
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T20:55:56.25352+00:00
-- url     : https://prove2.me/theorems/9846d0b2-a8af-5ee0-b351-4d2906c52086
-- title:
--   Forms Of Semilinear
-- statement:
--   Definitions and structural lemmas for Forms Of Semilinear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FormsOfSemilinear.lean

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
noncomputable section
namespace GlobalTheory.Mem.R3.DefLatBC
section Csd
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K)
end Csd
variable {K K' : Type} [Field K] [NumberField K] [StarRing K] [Field K'] [NumberField K'] [StarRing K']
  {G G' : Type} [Group G] [Fintype G] [Group G'] [Fintype G'] {Pl0 Pl0' : Type}
end GlobalTheory.Mem.R3.DefLatBC


