-- Prove2me | Definitions.hex_86.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedConvOfIntegralFlagLattice
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedConvOfIntegralFlagLattice
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T18:12:23.569099+00:00
-- url     : https://prove2.me/theorems/869ec5b1-cce1-512a-9266-949bce541b9d
-- title:
--   Fixed Conv Of Integral Flag Lattice
-- statement:
--   Definitions and structural lemmas for Fixed Conv Of Integral Flag Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedConvOfIntegralFlagLattice.lean

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_a9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotDvdAbsNormDifferent
import Definitions.hex_b2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
noncomputable section
namespace GlobalTheory.FixConvRow
end GlobalTheory.FixConvRow
namespace GlobalTheory.FixConvRow
open IsDedekindDomain
section Gen
variable {E : Type} [Field E] [NumberField E]
end Gen
end GlobalTheory.FixConvRow
namespace GlobalTheory.FixConvRow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.FixConvRow


