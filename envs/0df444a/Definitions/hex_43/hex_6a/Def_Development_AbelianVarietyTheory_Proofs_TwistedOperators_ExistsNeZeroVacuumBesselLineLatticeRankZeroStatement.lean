-- Prove2me | Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNeZeroVacuumBesselLineLatticeRankZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNeZeroVacuumBesselLineLatticeRankZeroStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T22:19:37.281512+00:00
-- url     : https://prove2.me/theorems/436ac0d2-5876-5b12-b90f-dbb89b835c04
-- title:
--   Exists Ne Zero Vacuum Bessel Line Lattice Rank Zero Statement
-- statement:
--   Definitions and structural lemmas for Exists Ne Zero Vacuum Bessel Line Lattice Rank Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsNeZeroVacuumBesselLineLatticeRankZeroStatement.lean

import Mathlib
import Definitions.hex_fe.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNeZeroVacuumBesselLineLatticeRankZero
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


