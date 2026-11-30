-- Prove2me | Definitions.hex_cf.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorLocalizedIntegersIdealInField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratorLocalizedIntegersIdealInField
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:05:19.908772+00:00
-- url     : https://prove2.me/theorems/cf3a5c6d-b23f-50fe-816b-87bfec4c5adf
-- title:
--   Exists Generator Localized Integers Ideal In Field
-- statement:
--   Definitions and structural lemmas for Exists Generator Localized Integers Ideal In Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGeneratorLocalizedIntegersIdealInField.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_d3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntBTmulBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.AdicSpan
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.LocIntPrincipal
variable (L : Type) [Field L] [NumberField L] (v : HeightOneSpectrum ℤ)
abbrev locS : Submonoid (𝓞 L) := Algebra.algebraMapSubmonoid (𝓞 L) v.asIdeal.primeCompl
theorem locS_le : locS L v ≤ nonZeroDivisors (𝓞 L) :=
  algebraMapSubmonoid_le_nonZeroDivisors_of_faithfulSMul _ v.asIdeal.primeCompl_le_nonZeroDivisors
abbrev locR : Subalgebra (𝓞 L) L := Localization.subalgebra.ofField L (locS L v) (locS_le L v)
instance : IsDedekindDomain (locR L v) :=
  IsLocalization.isDedekindDomain (𝓞 L) (locS_le L v) _
instance : IsPrincipalIdealRing (locR L v) :=
  IsDedekindDomain.isPrincipalIdealRing_localization_over_prime (𝓞 L) v.asIdeal v.ne_bot
end GlobalTheory.LocIntPrincipal


