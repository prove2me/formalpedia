-- Prove2me | Definitions.hex_7f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IndicatorHomSelfDualComponentsSchwartzBruhatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IndicatorHomSelfDualComponentsSchwartzBruhatStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T06:54:11.186954+00:00
-- url     : https://prove2.me/theorems/7f1ac331-30c2-5d70-825c-089419cac1d5
-- title:
--   Indicator Hom Self Dual Components Schwartz Bruhat Statement
-- statement:
--   Definitions and structural lemmas for Indicator Hom Self Dual Components Schwartz Bruhat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IndicatorHomSelfDualComponentsSchwartzBruhatStatement.lean

import Mathlib
import Definitions.hex_07.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IndicatorHomSelfDualComponentsSchwartzBruhat
import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.FinPl
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar


