-- Prove2me | Definitions.hex_54.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsEquivariantUnitaryCoefficientMapOnto
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsEquivariantUnitaryCoefficientMapOnto
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:00:14.091972+00:00
-- url     : https://prove2.me/theorems/548d0ee5-7277-5f98-b645-3067d02386c6
-- title:
--   Exists Equivariant Unitary Coefficient Map Onto
-- statement:
--   Definitions and structural lemmas for Exists Equivariant Unitary Coefficient Map Onto, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsEquivariantUnitaryCoefficientMapOnto.lean

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_54.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TensorTypesRealPlacesEquivSpanWeylModulesStatement
import Definitions.hex_96.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameComplementRealPlacesStatement
import Definitions.hex_5c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapFnOfEqValC
import Definitions.hex_5e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcParamEqWeightStepZeroAddRho
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St
end GlobalTheory.St


