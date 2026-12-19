-- Prove2me | Definitions.hex_ea.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissiblePeriodTwistOfIntegralRowsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissiblePeriodTwistOfIntegralRowsStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T08:17:28.585121+00:00
-- url     : https://prove2.me/theorems/ea2b2355-5fba-585e-b7c5-452226c0eb8a
-- title:
--   Admissible Period Twist Of Integral Rows Statement
-- statement:
--   Definitions and structural lemmas for Admissible Period Twist Of Integral Rows Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdmissiblePeriodTwistOfIntegralRowsStatement.lean

import Mathlib
import Definitions.hex_6f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissiblePeriodTwistOfIntegralRows
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar


