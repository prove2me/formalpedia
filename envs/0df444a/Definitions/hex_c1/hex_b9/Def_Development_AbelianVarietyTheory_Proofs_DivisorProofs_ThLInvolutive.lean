-- Prove2me | Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:06:19.57998+00:00
-- url     : https://prove2.me/theorems/c1b98b32-10e4-5fbd-a9dc-fca2d21ae060
-- title:
--   Th LInvolutive
-- statement:
--   Definitions and structural lemmas for Th LInvolutive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThLInvolutive.lean

import Mathlib
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
open GlobalTheory.BCT
namespace GlobalTheory.BCT.TwistInvol
end GlobalTheory.BCT.TwistInvol


