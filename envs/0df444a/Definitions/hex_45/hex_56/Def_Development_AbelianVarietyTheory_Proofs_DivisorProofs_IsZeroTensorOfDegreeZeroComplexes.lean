-- Prove2me | Definitions.hex_45.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroTensorOfDegreeZeroComplexes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroTensorOfDegreeZeroComplexes
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:16:51.347594+00:00
-- url     : https://prove2.me/theorems/45569954-6d7f-5cf0-82b2-2dfc08679c07
-- title:
--   Is Zero Tensor Of Degree Zero Complexes
-- statement:
--   Definitions and structural lemmas for Is Zero Tensor Of Degree Zero Complexes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsZeroTensorOfDegreeZeroComplexes.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_4e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSections
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
namespace GlobalTheory.EtC.TensZero
variable {R : Type} [CommRing R]
end GlobalTheory.EtC.TensZero


