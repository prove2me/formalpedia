-- Prove2me | Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepDiagonalCoordinatesMemComplementIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepDiagonalCoordinatesMemComplementIdeal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T22:00:17.905467+00:00
-- url     : https://prove2.me/theorems/f0e1937f-b118-5284-a0f4-3ba0450d161c
-- title:
--   Bessel Step Diagonal Coordinates Mem Complement Ideal
-- statement:
--   Definitions and structural lemmas for Bessel Step Diagonal Coordinates Mem Complement Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselStepDiagonalCoordinatesMemComplementIdeal.lean

import Mathlib
import Definitions.hex_d5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulMemComplId
import Definitions.hex_3b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StaircaseIdealConjugateInverse
import Definitions.hex_66.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMulInvIff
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
open GlobalTheory.XCharBF
noncomputable section
namespace GlobalTheory.XCharBF.DiagCoord
variable {D : D7}
end GlobalTheory.XCharBF.DiagCoord


