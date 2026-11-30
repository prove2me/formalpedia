-- Prove2me | Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:09:25.456912+00:00
-- url     : https://prove2.me/theorems/071c4d12-3e8b-4d7a-ab34-2075c09acdab
-- title:
--   Len RBase Change Subquotient
-- statement:
--   Definitions and structural lemmas for Len RBase Change Subquotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LenRBaseChangeSubquotient.lean

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
namespace GlobalTheory
section
variable {O : Type} [CommRing O] (O' : Type) [CommRing O'] [Algebra O O']
  {W : Type} [AddCommGroup W] [Module O W]
variable [IsDomain O] [IsDiscreteValuationRing O] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsLocalHom (algebraMap O O')]
end
end GlobalTheory


