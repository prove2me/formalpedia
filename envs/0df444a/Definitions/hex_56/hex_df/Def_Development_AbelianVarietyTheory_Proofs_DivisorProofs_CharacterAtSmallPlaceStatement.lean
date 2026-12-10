-- Prove2me | Definitions.hex_56.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtSmallPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtSmallPlaceStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T11:58:26.234666+00:00
-- url     : https://prove2.me/theorems/56df7c19-3f44-5ad6-8948-6e7889865ee8
-- title:
--   Character At Small Place Statement
-- statement:
--   Definitions and structural lemmas for Character At Small Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterAtSmallPlaceStatement.lean

import Mathlib
import Definitions.hex_3b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtSmallPlace
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open scoped TensorProduct


