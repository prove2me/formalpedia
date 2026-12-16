-- Prove2me | Definitions.hex_e4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointLeftTranslateRationalUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointLeftTranslateRationalUnitary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:01:57.13596+00:00
-- url     : https://prove2.me/theorems/e4aaad88-46fb-55a7-bbee-459526bb20fd
-- title:
--   Chart Point Left Translate Rational Unitary
-- statement:
--   Definitions and structural lemmas for Chart Point Left Translate Rational Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChartPointLeftTranslateRationalUnitary.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_7e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalCoordsConjUnitaryStandardFormStatement
import Definitions.hex_8d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnitaryAutColumnFieldOfStandardUnitaryMatrStatement
import Definitions.hex_cc.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedLatticeOfLinearAutImageEqMatrixImageStatement
import Definitions.hex_66.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelPrimeFunctionalsMoveRationalLatticeAutStatement
import Definitions.hex_81.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelFrameLiftUnitaryAutNearAdelicMatrixDepthOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
namespace GlobalTheory.TwRat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TwRat


