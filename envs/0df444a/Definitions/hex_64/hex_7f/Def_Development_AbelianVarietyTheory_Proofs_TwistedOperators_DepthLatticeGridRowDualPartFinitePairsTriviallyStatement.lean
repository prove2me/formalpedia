-- Prove2me | Definitions.hex_64.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowDualPartFinitePairsTriviallyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowDualPartFinitePairsTriviallyStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T21:56:23.068489+00:00
-- url     : https://prove2.me/theorems/647f6d7f-e96f-5fbb-b6bd-b8bf0f5469b3
-- title:
--   Depth Lattice Grid Row Dual Part Finite Pairs Trivially Statement
-- statement:
--   Definitions and structural lemmas for Depth Lattice Grid Row Dual Part Finite Pairs Trivially Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowDualPartFinitePairsTriviallyStatement.lean

import Mathlib
import Definitions.hex_68.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowDualPartFinitePairsTrivially
import Mathlib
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


