-- Prove2me | Definitions.hex_62.hex_89.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsLatticeDualZIdealMul
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_IsLatticeDualZIdealMul
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:38:36.326905+00:00
-- url     : https://prove2.me/theorems/62899a5d-238a-5e2a-9073-b458ef50f25f
-- title:
--   Is Lattice Dual ZIdeal Mul
-- statement:
--   Definitions and structural lemmas for Is Lattice Dual ZIdeal Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsLatticeDualZIdealMul.lean

import Mathlib
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_d3.hex_61.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CuspFormNormData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree
namespace GlobalTheory.CuspCharLattice
section General
variable {K : Type} [Field K] [NumberField K]
end General
variable {R : Ranks} {H : Host R} {n : ℕ}
end GlobalTheory.CuspCharLattice


