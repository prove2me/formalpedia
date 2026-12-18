-- Prove2me | Definitions.hex_99.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowZeroLeSelfDualHomLatticeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowZeroLeSelfDualHomLatticeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:54:20.80782+00:00
-- url     : https://prove2.me/theorems/9941a931-c45d-5cb7-9403-973b789cbe85
-- title:
--   Depth Lattice Grid Row Zero Le Self Dual Hom Lattice Statement
-- statement:
--   Definitions and structural lemmas for Depth Lattice Grid Row Zero Le Self Dual Hom Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthLatticeGridRowZeroLeSelfDualHomLatticeStatement.lean

import Mathlib
import Definitions.hex_b2.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowZeroLeSelfDualHomLattice
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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


