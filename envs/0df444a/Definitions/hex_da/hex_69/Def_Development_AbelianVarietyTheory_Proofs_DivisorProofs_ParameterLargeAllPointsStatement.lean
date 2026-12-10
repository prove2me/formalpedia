-- Prove2me | Definitions.hex_da.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterLargeAllPointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterLargeAllPointsStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T09:49:39.034984+00:00
-- url     : https://prove2.me/theorems/da69f14e-b2ac-5fb0-a1a9-58bfa24a3c27
-- title:
--   Parameter Large All Points Statement
-- statement:
--   Definitions and structural lemmas for Parameter Large All Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterLargeAllPointsStatement.lean

import Mathlib
import Definitions.hex_20.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterLargeAllPoints
import Definitions.hex_f3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtPtsImp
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie


