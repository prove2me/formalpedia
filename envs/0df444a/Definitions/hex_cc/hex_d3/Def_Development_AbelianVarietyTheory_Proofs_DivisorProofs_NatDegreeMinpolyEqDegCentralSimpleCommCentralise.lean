-- Prove2me | Definitions.hex_cc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyEqDegCentralSimpleCommCentralise
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyEqDegCentralSimpleCommCentralise
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:11:12.357494+00:00
-- url     : https://prove2.me/theorems/ccd37184-cc85-505e-9220-c346bc56be33
-- title:
--   Nat Degree Minpoly Eq Deg Central Simple Comm Centralise
-- statement:
--   Definitions and structural lemmas for Nat Degree Minpoly Eq Deg Central Simple Comm Centralise, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatDegreeMinpolyEqDegCentralSimpleCommCentralise.lean

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_6a.hex_57.Def_GroundTheory_Brauer_Degree
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyLeBaseChange
import Definitions.hex_da.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeCentralizerComm
import Definitions.hex_6d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyEqOfSeparableCommutantCommStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical ComplexOrder
namespace GlobalTheory.RegDeg
open Polynomial
end GlobalTheory.RegDeg


