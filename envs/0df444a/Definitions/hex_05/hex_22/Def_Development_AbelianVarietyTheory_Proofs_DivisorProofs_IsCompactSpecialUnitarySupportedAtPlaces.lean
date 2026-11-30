-- Prove2me | Definitions.hex_05.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactSpecialUnitarySupportedAtPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactSpecialUnitarySupportedAtPlaces
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T02:02:06.511136+00:00
-- url     : https://prove2.me/theorems/052288d5-5864-517d-a070-a536d65e9418
-- title:
--   Is Compact Special Unitary Supported At Places
-- statement:
--   Definitions and structural lemmas for Is Compact Special Unitary Supported At Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactSpecialUnitarySupportedAtPlaces.lean

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_b8.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousPlaceExtensionByZeroTensorOfPlaceStatement
import Definitions.hex_16.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryEquationBaseChangeAlgHomStatement
import Definitions.hex_77.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentAdeleOfPlacesMulEqSumComponentsStatement
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedSpecialUnitarySupportedAtPlacesStatement
import Definitions.hex_6d.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactSpecialUnitarySupportedAtPlacesTer
import Definitions.hex_5a.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PlaneStrongApproxGeneratorImports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open scoped Pointwise
noncomputable section
namespace GlobalTheory.SUSuppCompact
end GlobalTheory.SUSuppCompact
end


