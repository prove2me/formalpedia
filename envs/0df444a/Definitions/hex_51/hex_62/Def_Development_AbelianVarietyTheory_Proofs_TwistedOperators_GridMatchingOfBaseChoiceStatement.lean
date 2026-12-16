-- Prove2me | Definitions.hex_51.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridMatchingOfBaseChoiceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridMatchingOfBaseChoiceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:27:41.304317+00:00
-- url     : https://prove2.me/theorems/51626d72-33fc-5942-aba9-bcceb72a56c7
-- title:
--   Grid Matching Of Base Choice Statement
-- statement:
--   Definitions and structural lemmas for Grid Matching Of Base Choice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridMatchingOfBaseChoiceStatement.lean

import Mathlib
import Definitions.hex_8e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridMatchingOfBaseChoice
import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAllTiedPerTied
import Definitions.hex_5e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAutFunOfMemCusp
import Definitions.hex_54.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAutFunTransportS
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar


