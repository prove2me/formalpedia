-- Prove2me | Definitions.hex_a2.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftNsmulMemCompletedHomLatticeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftNsmulMemCompletedHomLatticeStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:36:31.595903+00:00
-- url     : https://prove2.me/theorems/a28f66af-4313-57ef-8c42-77de89b1a2ce
-- title:
--   Theta Lift Nsmul Mem Completed Hom Lattice Statement
-- statement:
--   Definitions and structural lemmas for Theta Lift Nsmul Mem Completed Hom Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaLiftNsmulMemCompletedHomLatticeStatement.lean

import Mathlib
import Definitions.hex_03.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftNsmulMemCompletedHomLattice
import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


