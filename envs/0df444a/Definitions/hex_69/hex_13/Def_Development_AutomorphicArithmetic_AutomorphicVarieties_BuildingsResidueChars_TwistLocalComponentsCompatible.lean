-- Prove2me | Definitions.hex_69.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_TwistLocalComponentsCompatible
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_TwistLocalComponentsCompatible
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T12:58:31.616253+00:00
-- url     : https://prove2.me/theorems/6913e2e4-ef92-51b9-9ad8-7ac09f92dfa4
-- title:
--   Twist Local Components Compatible
-- statement:
--   Definitions and structural lemmas for Twist Local Components Compatible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/TwistLocalComponentsCompatible.lean

import Definitions.hex_36.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GuDefs
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CuspRep.ParLaws GlobalTheory.LocGL
open UpperTheory.V.Af UpperTheory.V.Af.Gu
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


