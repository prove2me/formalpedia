-- Prove2me | Definitions.hex_54.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletedDiagonalCoordinateMemCompletionConjAA
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletedDiagonalCoordinateMemCompletionConjAA
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T01:23:58.73543+00:00
-- url     : https://prove2.me/theorems/544422c7-5aa7-5c24-a9bf-73cb7f41e657
-- title:
--   Completed Diagonal Coordinate Mem Completion Conj AA
-- statement:
--   Definitions and structural lemmas for Completed Diagonal Coordinate Mem Completion Conj AA, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CompletedDiagonalCoordinateMemCompletionConjAA.lean

import Mathlib
import Definitions.hex_d5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulMemComplId
import Definitions.hex_38.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselVertexLatticeSplitsAlongWitt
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
namespace GlobalTheory.XCharBF.HatCoord
open GlobalTheory.MonoBes
open scoped Pointwise
variable {D : D7}
section SlopeTestRemainingChoices
variable {A B B₀ : HSp D} {c ρ : ℕ}
end SlopeTestRemainingChoices
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {F : Frames G}
end GlobalTheory.XCharBF.HatCoord
end


