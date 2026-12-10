-- Prove2me | Definitions.hex_f1.hex_57.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsInvariantPosDefHermitianFormAutFormUnitary
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ExistsInvariantPosDefHermitianFormAutFormUnitary
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T10:16:24.06681+00:00
-- url     : https://prove2.me/theorems/f15745d9-bde1-5688-8da7-7955a2602125
-- title:
--   Exists Invariant Pos Def Hermitian Form Aut Form Unitary
-- statement:
--   Definitions and structural lemmas for Exists Invariant Pos Def Hermitian Form Aut Form Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsInvariantPosDefHermitianFormAutFormUnitary.lean

import Mathlib
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_f4.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeHermitianPairing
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


