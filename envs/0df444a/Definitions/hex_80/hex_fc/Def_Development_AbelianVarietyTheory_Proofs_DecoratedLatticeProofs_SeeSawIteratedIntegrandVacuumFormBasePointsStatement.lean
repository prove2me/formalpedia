-- Prove2me | Definitions.hex_80.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawIteratedIntegrandVacuumFormBasePointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawIteratedIntegrandVacuumFormBasePointsStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-09T18:57:43.650322+00:00
-- url     : https://prove2.me/theorems/80fcef82-f3eb-5e5c-99f7-28b3e95051d6
-- title:
--   See Saw Iterated Integrand Vacuum Form Base Points Statement
-- statement:
--   Definitions and structural lemmas for See Saw Iterated Integrand Vacuum Form Base Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawIteratedIntegrandVacuumFormBasePointsStatement.lean

import Mathlib
import Definitions.hex_9c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawIteratedIntegrandVacuumFormBasePoints
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


