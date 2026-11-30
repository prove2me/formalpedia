-- Prove2me | Definitions.hex_d9.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_CoeCj
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_CoeCj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:09:00.925417+00:00
-- url     : https://prove2.me/theorems/d9631a6c-66b8-457b-96cc-6961a2cbdd42
-- title:
--   Coe Cj
-- statement:
--   Definitions and structural lemmas for Coe Cj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/CoeCj.lean

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace PI.NRL
open NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E]
theorem star_int (x : 𝓞 E) : ∃ y : 𝓞 E, (y : E) = star (x : E) := by
  have h : IsIntegral ℤ (star (x : E)) := by
    have := (RingOfIntegers.isIntegral_coe x).map (starRingEnd E).toIntAlgHom
    exact this
  exact ⟨⟨star (x : E), h⟩, rfl⟩
def cj (x : 𝓞 E) : 𝓞 E := Classical.choose (star_int x)
end PI.NRL


