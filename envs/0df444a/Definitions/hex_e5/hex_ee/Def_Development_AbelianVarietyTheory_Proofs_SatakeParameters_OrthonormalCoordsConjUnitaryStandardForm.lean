-- Prove2me | Definitions.hex_e5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalCoordsConjUnitaryStandardForm
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalCoordsConjUnitaryStandardForm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T22:00:07.265405+00:00
-- url     : https://prove2.me/theorems/e5ee8c66-0418-581f-b77f-cb916e330036
-- title:
--   Orthonormal Coords Conj Unitary Standard Form
-- statement:
--   Definitions and structural lemmas for Orthonormal Coords Conj Unitary Standard Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrthonormalCoordsConjUnitaryStandardForm.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
namespace GlobalTheory
end GlobalTheory


