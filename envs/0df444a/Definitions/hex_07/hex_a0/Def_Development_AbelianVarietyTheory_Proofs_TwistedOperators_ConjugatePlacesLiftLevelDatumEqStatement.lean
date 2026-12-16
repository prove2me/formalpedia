-- Prove2me | Definitions.hex_07.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatePlacesLiftLevelDatumEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatePlacesLiftLevelDatumEqStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:06:07.458965+00:00
-- url     : https://prove2.me/theorems/07a0d0f3-6e66-5262-be75-e31e20b0ef0b
-- title:
--   Conjugate Places Lift Level Datum Eq Statement
-- statement:
--   Definitions and structural lemmas for Conjugate Places Lift Level Datum Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugatePlacesLiftLevelDatumEqStatement.lean

import Mathlib
import Definitions.hex_95.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatePlacesLiftLevelDatumEq
import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


