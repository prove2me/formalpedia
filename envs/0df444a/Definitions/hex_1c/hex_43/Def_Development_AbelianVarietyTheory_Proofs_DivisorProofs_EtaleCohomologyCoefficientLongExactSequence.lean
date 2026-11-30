-- Prove2me | Definitions.hex_1c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyCoefficientLongExactSequence
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyCoefficientLongExactSequence
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T23:01:58.511315+00:00
-- url     : https://prove2.me/theorems/1c43b224-a13d-52ec-b76f-95589cdf944f
-- title:
--   Etale Cohomology Coefficient Long Exact Sequence
-- statement:
--   Definitions and structural lemmas for Etale Cohomology Coefficient Long Exact Sequence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCohomologyCoefficientLongExactSequence.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_13.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHypercohomologyIsoOfInjectiveResolution
import Definitions.hex_4a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyMappingConeSecondVariableExact
import Definitions.hex_36.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleCompHomComplexAssocOnCohomologyClasses
import Definitions.hex_64.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactMappingConeResolutionHomotopyEquivStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.EtC.CoefSeq
variable {R : Type} [CommRing R]
end GlobalTheory.EtC.CoefSeq


