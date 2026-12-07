-- Prove2me | Definitions.hex_55.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrthogonalSummandProjectionMemLatticeOfSplitsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrthogonalSummandProjectionMemLatticeOfSplitsStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T21:56:42.15177+00:00
-- url     : https://prove2.me/theorems/55dbac6a-1a25-547f-9c18-f912a276cb44
-- title:
--   Orthogonal Summand Projection Mem Lattice Of Splits Statement
-- statement:
--   Definitions and structural lemmas for Orthogonal Summand Projection Mem Lattice Of Splits Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OrthogonalSummandProjectionMemLatticeOfSplitsStatement.lean

import Mathlib
import Definitions.hex_56.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrthogonalSummandProjectionMemLatticeOfSplits
import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin


