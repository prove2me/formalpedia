-- Prove2me | Definitions.hex_36.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualLatticeCosetIndicatorIsSchwartzBruhatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualLatticeCosetIndicatorIsSchwartzBruhatStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T22:10:50.274622+00:00
-- url     : https://prove2.me/theorems/363880e1-c67b-5274-94aa-f5d54a24ef94
-- title:
--   Dual Lattice Coset Indicator Is Schwartz Bruhat Statement
-- statement:
--   Definitions and structural lemmas for Dual Lattice Coset Indicator Is Schwartz Bruhat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DualLatticeCosetIndicatorIsSchwartzBruhatStatement.lean

import Mathlib
import Definitions.hex_b9.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualLatticeCosetIndicatorIsSchwartzBruhat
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


