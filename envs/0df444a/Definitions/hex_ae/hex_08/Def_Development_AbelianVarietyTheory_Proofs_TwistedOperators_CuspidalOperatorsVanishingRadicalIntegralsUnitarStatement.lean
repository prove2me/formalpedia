-- Prove2me | Definitions.hex_ae.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspidalOperatorsVanishingRadicalIntegralsUnitarStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspidalOperatorsVanishingRadicalIntegralsUnitarStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:19:24.666824+00:00
-- url     : https://prove2.me/theorems/ae08c671-5bc6-597f-ae87-d0050882feb4
-- title:
--   Cuspidal Operators Vanishing Radical Integrals Unitar Statement
-- statement:
--   Definitions and structural lemmas for Cuspidal Operators Vanishing Radical Integrals Unitar Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspidalOperatorsVanishingRadicalIntegralsUnitarStatement.lean

import Mathlib
import Definitions.hex_b3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspidalOperatorsVanishingRadicalIntegralsUnitary
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Cusp GlobalTheory.IndefiniteRowSideFullHecke.CuspidalNoRadicalFixed


