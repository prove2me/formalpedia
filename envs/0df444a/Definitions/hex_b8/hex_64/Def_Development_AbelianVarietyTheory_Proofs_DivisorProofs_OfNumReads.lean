-- Prove2me | Definitions.hex_b8.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfNumReads
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfNumReads
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:28:11.807776+00:00
-- url     : https://prove2.me/theorems/b864bb0a-be65-5518-bedc-67e12a2f62e7
-- title:
--   Of Num Reads
-- statement:
--   Definitions and structural lemmas for Of Num Reads, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OfNumReads.lean

import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
namespace GlobalTheory.ColRows.NumReads
open Formalism.LatticeIndexTer (ph)
end GlobalTheory.ColRows.NumReads


