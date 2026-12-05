-- Prove2me | Definitions.hex_25.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThUContinuousInvol
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThUContinuousInvol
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T22:47:22.485968+00:00
-- url     : https://prove2.me/theorems/259ced19-be4e-5fd4-8eb9-2d3e2a231d4e
-- title:
--   Th UContinuous Invol
-- statement:
--   Definitions and structural lemmas for Th UContinuous Invol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThUContinuousInvol.lean

import Mathlib
import Definitions.hex_a3.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbEqFinsum
import Definitions.hex_47.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSrcMemOrb
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.EulerTw
end GlobalTheory.EulerTw


