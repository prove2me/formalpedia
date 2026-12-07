-- Prove2me | Definitions.hex_37.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdeleIdempotentSmulMemLatticeCompletionAtPlace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdeleIdempotentSmulMemLatticeCompletionAtPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T21:30:43.619255+00:00
-- url     : https://prove2.me/theorems/37b2a18a-0aba-5f4f-8f48-c86bd1f64ede
-- title:
--   Adele Idempotent Smul Mem Lattice Completion At Place
-- statement:
--   Definitions and structural lemmas for Adele Idempotent Smul Mem Lattice Completion At Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdeleIdempotentSmulMemLatticeCompletionAtPlace.lean

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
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
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000
namespace GlobalTheory.FinPlLoc
end GlobalTheory.FinPlLoc


