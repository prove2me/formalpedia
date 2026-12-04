-- Prove2me | Definitions.hex_32.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsIntegers
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsIntegers
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:40:18.97209+00:00
-- url     : https://prove2.me/theorems/32612df5-5e5d-5dd5-84b2-a0f428c4c0da
-- title:
--   Exists Open Subgroups Integers
-- statement:
--   Definitions and structural lemmas for Exists Open Subgroups Integers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenSubgroupsIntegers.lean

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNatMulIntegralMatricesSubsetOpenAddSubgrou
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace GlobalTheory.SBBox
variable {F : Type} [Field F] [NumberField F]
def ballR (r : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : AddSubgroup (v.adicCompletion F) :=
  Valued.v.leAddSubgroup (v.intValuation r)
end GlobalTheory.SBBox
namespace GlobalTheory.SBBox
end GlobalTheory.SBBox


