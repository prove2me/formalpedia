-- Prove2me | Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationCommHeisenbergIntertwiner
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationCommHeisenbergIntertwiner
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:44:42.640546+00:00
-- url     : https://prove2.me/theorems/ff591b40-8817-5c10-acfc-da22fe5b1912
-- title:
--   Weil Representation Comm Heisenberg Intertwiner
-- statement:
--   Definitions and structural lemmas for Weil Representation Comm Heisenberg Intertwiner, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeilRepresentationCommHeisenbergIntertwiner.lean

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_e9.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelLatticesFormSelfDualTriples
import Definitions.hex_09.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRationalPointOfMemMovedThetaLattice
import Definitions.hex_a0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsThetaLatticeCorrespondenceWeilOperatorStatement
import Definitions.hex_e4.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationThetaMovedLatticeStatement
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaFunctionsAllLevelsClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
noncomputable section
namespace GlobalTheory.WeilInter
variable {D : D7} {N N' : ℕ}
end GlobalTheory.WeilInter


