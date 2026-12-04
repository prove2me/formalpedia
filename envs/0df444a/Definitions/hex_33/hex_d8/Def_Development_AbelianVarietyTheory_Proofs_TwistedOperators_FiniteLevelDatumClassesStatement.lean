-- Prove2me | Definitions.hex_33.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteLevelDatumClassesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteLevelDatumClassesStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:52:08.458322+00:00
-- url     : https://prove2.me/theorems/33d8b7ef-c09e-5eaa-9991-3d7a45001921
-- title:
--   Finite Level Datum Classes Statement
-- statement:
--   Definitions and structural lemmas for Finite Level Datum Classes Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteLevelDatumClassesStatement.lean

import Mathlib
import Definitions.hex_04.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteLevelDatumClasses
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


