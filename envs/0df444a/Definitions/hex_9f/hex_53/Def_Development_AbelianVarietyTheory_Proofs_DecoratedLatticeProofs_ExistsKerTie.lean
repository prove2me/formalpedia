-- Prove2me | Definitions.hex_9f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsKerTie
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsKerTie
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:26:21.737836+00:00
-- url     : https://prove2.me/theorems/9f535e64-9103-5757-b0b8-3d5d048ddabb
-- title:
--   Exists Ker Tie
-- statement:
--   Definitions and structural lemmas for Exists Ker Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsKerTie.lean

import Mathlib
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Definitions.hex_46.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTrueWith
import Definitions.hex_db.hex_90.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltCols
import Definitions.hex_d7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerEntTiedWithEnt
import Definitions.hex_20.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelEntriesCompatibleTrueColumns
import Definitions.hex_db.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelChoicesStandardTrueColumns
import Definitions.hex_25.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfIsAllOfSame
import Definitions.hex_f2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ErrXSPiAndVal
import Definitions.hex_18.hex_72.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsStdFStdLvC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section BaseLevels₂
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
end BaseLevels₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Core GlobalTheory.Core.Cls NumberField IsDedekindDomain GlobalTheory.Mem.Db Formalism.L2 Formalism.L2.Ker Formalism.L2.Forms


