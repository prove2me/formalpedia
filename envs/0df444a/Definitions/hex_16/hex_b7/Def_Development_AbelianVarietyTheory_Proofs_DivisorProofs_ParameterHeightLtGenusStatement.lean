-- Prove2me | Definitions.hex_16.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterHeightLtGenusStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterHeightLtGenusStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T10:07:17.197258+00:00
-- url     : https://prove2.me/theorems/16b73546-fb5a-5068-8a70-1a19ac45272c
-- title:
--   Parameter Height Lt Genus Statement
-- statement:
--   Definitions and structural lemmas for Parameter Height Lt Genus Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterHeightLtGenusStatement.lean

import Mathlib
import Definitions.hex_51.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterHeightLtGenus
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


