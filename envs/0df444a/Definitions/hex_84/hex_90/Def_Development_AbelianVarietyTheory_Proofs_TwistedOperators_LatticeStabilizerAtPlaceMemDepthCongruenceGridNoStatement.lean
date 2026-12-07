-- Prove2me | Definitions.hex_84.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeStabilizerAtPlaceMemDepthCongruenceGridNoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeStabilizerAtPlaceMemDepthCongruenceGridNoStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T21:58:30.369904+00:00
-- url     : https://prove2.me/theorems/84902499-5067-59c7-8e09-70d71369959f
-- title:
--   Lattice Stabilizer At Place Mem Depth Congruence Grid No Statement
-- statement:
--   Definitions and structural lemmas for Lattice Stabilizer At Place Mem Depth Congruence Grid No Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeStabilizerAtPlaceMemDepthCongruenceGridNoStatement.lean

import Mathlib
import Definitions.hex_6b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeStabilizerAtPlaceMemDepthCongruenceGridNo
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin


