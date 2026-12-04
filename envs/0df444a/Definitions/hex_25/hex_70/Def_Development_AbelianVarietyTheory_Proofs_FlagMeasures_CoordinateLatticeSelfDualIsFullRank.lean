-- Prove2me | Definitions.hex_25.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordinateLatticeSelfDualIsFullRank
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordinateLatticeSelfDualIsFullRank
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:35:41.61794+00:00
-- url     : https://prove2.me/theorems/2570b815-845f-5975-a0d7-096b145f62d4
-- title:
--   Coordinate Lattice Self Dual Is Full Rank
-- statement:
--   Definitions and structural lemmas for Coordinate Lattice Self Dual Is Full Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoordinateLatticeSelfDualIsFullRank.lean

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.G
end GlobalTheory.St.G


