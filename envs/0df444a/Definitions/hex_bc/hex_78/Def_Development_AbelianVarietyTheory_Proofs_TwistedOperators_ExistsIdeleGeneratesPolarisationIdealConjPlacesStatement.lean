-- Prove2me | Definitions.hex_bc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdeleGeneratesPolarisationIdealConjPlacesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdeleGeneratesPolarisationIdealConjPlacesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:07:51.232814+00:00
-- url     : https://prove2.me/theorems/bc781187-42de-53ac-b276-9a48323c92e1
-- title:
--   Exists Idele Generates Polarisation Ideal Conj Places Statement
-- statement:
--   Definitions and structural lemmas for Exists Idele Generates Polarisation Ideal Conj Places Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIdeleGeneratesPolarisationIdealConjPlacesStatement.lean

import Mathlib
import Definitions.hex_a1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdeleGeneratesPolarisationIdealConjPlaces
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


