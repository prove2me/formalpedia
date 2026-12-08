-- Prove2me | Definitions.hex_ea.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSchwartzBruhatExtByZeroOfSplitPlaceHalfStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSchwartzBruhatExtByZeroOfSplitPlaceHalfStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T02:04:28.527917+00:00
-- url     : https://prove2.me/theorems/ea54e029-774a-5760-8eb3-857102c87540
-- title:
--   Exists Schwartz Bruhat Ext By Zero Of Split Place Half Statement
-- statement:
--   Definitions and structural lemmas for Exists Schwartz Bruhat Ext By Zero Of Split Place Half Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSchwartzBruhatExtByZeroOfSplitPlaceHalfStatement.lean

import Mathlib
import Definitions.hex_8a.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSchwartzBruhatExtByZeroOfSplitPlaceHalf
import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatIndLastKerRow
import Definitions.hex_51.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineModelKappaTransformIsLocalModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair cosetInd withRow)
open GlobalTheory.FinPl.ExtZero (colFun rowFun)


