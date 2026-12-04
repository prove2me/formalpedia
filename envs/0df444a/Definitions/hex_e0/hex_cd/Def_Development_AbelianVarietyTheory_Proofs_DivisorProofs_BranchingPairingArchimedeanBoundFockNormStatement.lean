-- Prove2me | Definitions.hex_e0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingPairingArchimedeanBoundFockNormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingPairingArchimedeanBoundFockNormStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T18:51:38.835994+00:00
-- url     : https://prove2.me/theorems/e0cd5ae1-f6d8-56f3-9cda-6be4274ef469
-- title:
--   Branching Pairing Archimedean Bound Fock Norm Statement
-- statement:
--   Definitions and structural lemmas for Branching Pairing Archimedean Bound Fock Norm Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BranchingPairingArchimedeanBoundFockNormStatement.lean

import Mathlib
import Definitions.hex_b5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingPairingArchimedeanBoundFockNorm
import Mathlib
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BrPairFApply
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_53.hex_39.Def_Formalism_PieriBlockIdeals_StatementLA
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


