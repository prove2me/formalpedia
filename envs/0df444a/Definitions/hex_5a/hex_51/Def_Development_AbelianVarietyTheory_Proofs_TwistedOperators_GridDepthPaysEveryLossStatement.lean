-- Prove2me | Definitions.hex_5a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridDepthPaysEveryLossStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridDepthPaysEveryLossStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T21:07:34.142827+00:00
-- url     : https://prove2.me/theorems/5a51f44b-86c1-5c55-b7a6-7ca3c6f93be5
-- title:
--   Grid Depth Pays Every Loss Statement
-- statement:
--   Definitions and structural lemmas for Grid Depth Pays Every Loss Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDepthPaysEveryLossStatement.lean

import Mathlib
import Definitions.hex_5b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridDepthPaysEveryLoss
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


