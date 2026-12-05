-- Prove2me | solution 1 for GlobalTheory.T.smith_normal_form_exists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:41:56.720829+00:00
-- url     : https://prove2.me/submissions/36f09aaf-d339-44c1-8dbc-e1676e212daf

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SmithNormalFormExists
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_fc.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SmithNormalFormExistsStatement
import Theorems.hex_52.hex_dc.Thm_GlobalTheory_CompanionTheory_InertSmith_smith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.InertZeta
set_option maxHeartbeats 1000000
theorem solution : Smith := by
  first | exact @GlobalTheory.CompanionTheory.InertSmith.smith | exact GlobalTheory.CompanionTheory.InertSmith.smith | (intros; apply GlobalTheory.CompanionTheory.InertSmith.smith <;> assumption)
