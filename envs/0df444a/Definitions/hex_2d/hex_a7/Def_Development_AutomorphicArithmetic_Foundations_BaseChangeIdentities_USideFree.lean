-- Prove2me | Definitions.hex_2d.hex_a7.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_USideFree
-- name    : Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_USideFree
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T18:08:17.168555+00:00
-- url     : https://prove2.me/theorems/2da78bf9-7f12-5f32-ab09-9de26f1cf50e
-- title:
--   USide Free
-- statement:
--   Definitions and structural lemmas for USide Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/USideFree.lean

import Definitions.hex_dd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLevelOfFixed
import Definitions.hex_0b.hex_69.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_UnitaryGeometricSideSeparableTest
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.BCT
end GlobalTheory.BCT


