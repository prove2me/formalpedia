-- Prove2me | Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedBasisSaturatedIsotropicFlag
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedBasisSaturatedIsotropicFlag
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:54:20.501076+00:00
-- url     : https://prove2.me/theorems/4608602c-fc54-51c4-959b-af463c76ec23
-- title:
--   Exists Adapted Basis Saturated Isotropic Flag
-- statement:
--   Definitions and structural lemmas for Exists Adapted Basis Saturated Isotropic Flag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdaptedBasisSaturatedIsotropicFlag.lean

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasSignatureComplement
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_78.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianSpacesSameSignatureIsometric
import Definitions.hex_6b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDual
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsComplOfSaturated
import Definitions.hex_93.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutInstDegreeRootDiscriminantRank
import Definitions.hex_c3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsProjector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
namespace GlobalTheory.AdaptedExists
end GlobalTheory.AdaptedExists


