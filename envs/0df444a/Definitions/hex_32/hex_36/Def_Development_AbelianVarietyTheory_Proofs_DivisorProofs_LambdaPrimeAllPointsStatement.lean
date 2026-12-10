-- Prove2me | Definitions.hex_32.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaPrimeAllPointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaPrimeAllPointsStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T09:42:24.036894+00:00
-- url     : https://prove2.me/theorems/3236b49f-9c8c-53ab-9c18-afc64c1800a9
-- title:
--   Lambda Prime All Points Statement
-- statement:
--   Definitions and structural lemmas for Lambda Prime All Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LambdaPrimeAllPointsStatement.lean

import Mathlib
import Definitions.hex_39.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaPrimeAllPoints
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


