-- Prove2me | Definitions.hex_ce.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongLevRelIndexLe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongLevRelIndexLe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T13:41:57.57048+00:00
-- url     : https://prove2.me/theorems/ce078aac-41e5-5092-a1bf-caa41fef40f2
-- title:
--   Cong Lev Rel Index Le
-- statement:
--   Definitions and structural lemmas for Cong Lev Rel Index Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CongLevRelIndexLe.lean

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_34.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
namespace GlobalTheory.CongIdx
variable {D : D7}
end GlobalTheory.CongIdx


