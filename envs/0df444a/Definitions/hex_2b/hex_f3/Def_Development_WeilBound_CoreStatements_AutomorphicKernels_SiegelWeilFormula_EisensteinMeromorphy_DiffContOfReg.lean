-- Prove2me | Definitions.hex_2b.hex_f3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_EisensteinMeromorphy_DiffContOfReg
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_EisensteinMeromorphy_DiffContOfReg
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T20:56:19.087632+00:00
-- url     : https://prove2.me/theorems/2bf3dd18-c82d-5751-b932-236368dc6c9a
-- title:
--   Diff Cont Of Reg
-- statement:
--   Definitions and structural lemmas for Diff Cont Of Reg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/EisensteinMeromorphy/DiffContOfReg.lean

import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Set GlobalTheory.Cont GlobalTheory.ThK.Dbl
namespace PositivityTheory.SiegelWeilFormula.Khead
variable {X : Type} [TopologicalSpace X] {h : X → ℝ}
end PositivityTheory.SiegelWeilFormula.Khead


