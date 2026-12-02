-- Prove2me | Definitions.hex_e6.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceDescentLocalEquivalence
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceDescentLocalEquivalence
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T10:41:04.620976+00:00
-- url     : https://prove2.me/theorems/e6c19776-7162-5c5d-aefa-429a9d01f8fc
-- title:
--   Etale Space Descent Local Equivalence
-- statement:
--   Definitions and structural lemmas for Etale Space Descent Local Equivalence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceDescentLocalEquivalence.lean

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_22.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanQuasiIsoOfLocalQuasiIsoBoundedBelowDescentStatement
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexFunctorDegreeTermAugmentedExactResolutionStatement
import Definitions.hex_71.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyComplexOfSheafCocycleClassPropertiesStatement
import Definitions.hex_88.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtaleCohomologyEquivalenceIffElementwiseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
namespace GlobalTheory.EtC.Descent
end GlobalTheory.EtC.Descent


