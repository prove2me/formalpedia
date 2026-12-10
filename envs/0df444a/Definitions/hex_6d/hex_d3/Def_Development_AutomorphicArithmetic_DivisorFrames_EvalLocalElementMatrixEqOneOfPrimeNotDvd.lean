-- Prove2me | Definitions.hex_6d.hex_d3.Def_Development_AutomorphicArithmetic_DivisorFrames_EvalLocalElementMatrixEqOneOfPrimeNotDvd
-- name    : Development_AutomorphicArithmetic_DivisorFrames_EvalLocalElementMatrixEqOneOfPrimeNotDvd
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T10:21:20.013727+00:00
-- url     : https://prove2.me/theorems/6dd3f502-33a6-5ab0-bf7b-25a84365e7b2
-- title:
--   Eval Local Element Matrix Eq One Of Prime Not Dvd
-- statement:
--   Definitions and structural lemmas for Eval Local Element Matrix Eq One Of Prime Not Dvd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/EvalLocalElementMatrixEqOneOfPrimeNotDvd.lean

import Mathlib
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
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
open NumberField IsDedekindDomain TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR GlobalTheory.UnitaryBC GlobalTheory.FrameAut Formalism.CohomologicalDescent.DepthNonnegative
attribute [local instance] Formalism.BasicNotions.Host.cmStar


