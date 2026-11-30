-- Prove2me | Definitions.hex_09.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormSubRight
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormSubRight
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T09:20:23.355356+00:00
-- url     : https://prove2.me/theorems/09f3af3c-2df7-4d12-8a57-fda89ad1ab36
-- title:
--   Form Sub Right
-- statement:
--   Definitions and structural lemmas for Form Sub Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FormSubRight.lean

import Mathlib
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_07.hex_8a.Def_Formalism_HermitianCurvature_BigCellVanishingOfCommute
import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
noncomputable section
namespace GlobalTheory.WigSh.OmgNorm
open Formalism.FourierDecayAlt.P.Dx2.DF
section form
variable {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
end form
variable {k r : ℕ}
end GlobalTheory.WigSh.OmgNorm


