-- Prove2me | Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegerConjPrescribedResiduesPlacesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegerConjPrescribedResiduesPlacesStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:46:49.780486+00:00
-- url     : https://prove2.me/theorems/12627e66-ab6c-5002-a571-2731357495dc
-- title:
--   Exists Integer Conj Prescribed Residues Places Statement
-- statement:
--   Definitions and structural lemmas for Exists Integer Conj Prescribed Residues Places Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIntegerConjPrescribedResiduesPlacesStatement.lean

import Mathlib
import Definitions.hex_5e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegerConjPrescribedResiduesPlaces
import Mathlib
import Definitions.hex_88.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LamHomApply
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


