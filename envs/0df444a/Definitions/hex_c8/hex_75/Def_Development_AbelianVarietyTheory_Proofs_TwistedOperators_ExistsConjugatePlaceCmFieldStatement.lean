-- Prove2me | Definitions.hex_c8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsConjugatePlaceCmFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsConjugatePlaceCmFieldStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:43:31.256434+00:00
-- url     : https://prove2.me/theorems/c8754b64-5ea5-53aa-a71a-8e1b480b4170
-- title:
--   Exists Conjugate Place Cm Field Statement
-- statement:
--   Definitions and structural lemmas for Exists Conjugate Place Cm Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsConjugatePlaceCmFieldStatement.lean

import Mathlib
import Definitions.hex_82.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsConjugatePlaceCmField
import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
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


