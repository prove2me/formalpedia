-- Prove2me | Definitions.hex_b3.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedLatticeDatumMainPartMemSchwartzBruhatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedLatticeDatumMainPartMemSchwartzBruhatStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T21:45:12.963795+00:00
-- url     : https://prove2.me/theorems/b3376ee6-d219-582d-9675-40a11079a167
-- title:
--   Glued Lattice Datum Main Part Mem Schwartz Bruhat Statement
-- statement:
--   Definitions and structural lemmas for Glued Lattice Datum Main Part Mem Schwartz Bruhat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GluedLatticeDatumMainPartMemSchwartzBruhatStatement.lean

import Mathlib
import Definitions.hex_ba.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedLatticeDatumMainPartMemSchwartzBruhat
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix IsLocalRing GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (cosetInd mainDatum)
open GlobalTheory.FinPl.Comm (fpair)


