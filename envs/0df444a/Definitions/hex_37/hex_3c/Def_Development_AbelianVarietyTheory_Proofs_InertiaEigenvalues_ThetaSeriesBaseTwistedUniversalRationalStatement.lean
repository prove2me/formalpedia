-- Prove2me | Definitions.hex_37.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesBaseTwistedUniversalRationalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesBaseTwistedUniversalRationalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:27:54.155666+00:00
-- url     : https://prove2.me/theorems/373c79dd-0e20-5c51-a1ef-5090eba30647
-- title:
--   Theta Series Base Twisted Universal Rational Statement
-- statement:
--   Definitions and structural lemmas for Theta Series Base Twisted Universal Rational Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaSeriesBaseTwistedUniversalRationalStatement.lean

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesBaseTwistedUniversalRational
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf
import Definitions.hex_c9.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LevelOfOfSameBut
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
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
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.SeriesTie GlobalTheory.BigOn.Exp
attribute [local instance] Formalism.BasicNotions.Host.cmStar


