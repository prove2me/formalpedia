-- Prove2me | Definitions.hex_d5.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCocompact_IsReducedInfiniteAdeleRing
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCocompact_IsReducedInfiniteAdeleRing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T12:05:39.865368+00:00
-- url     : https://prove2.me/theorems/d5a76ce9-1f2b-5a97-8281-0891aa36e83f
-- title:
--   Is Reduced Infinite Adele Ring
-- statement:
--   Definitions and structural lemmas for Is Reduced Infinite Adele Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnipotentCocompact/IsReducedInfiniteAdeleRing.lean

import Mathlib
import Definitions.hex_12.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCocompact_AdeleUnip
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped RestrictedProduct
namespace PI.UnipCocptD
open PI.UnipApproxD
instance isReduced_finiteAdeleRing (F : Type) [Field F] [NumberField F] :
    IsReduced (FiniteAdeleRing (𝓞 F) F) := by
  have : IsReduced (Πʳ v : HeightOneSpectrum (𝓞 F), [v.adicCompletion F, v.adicCompletionIntegers F]) := by
    refine ⟨fun x ⟨k, hk⟩ => ?_⟩
    apply RestrictedProduct.ext
    intro v
    have h2 : (x v) ^ k = 0 := by
      rw [← RestrictedProduct.pow_apply, hk]
      rfl
    rw [IsReduced.eq_zero (x v) ⟨k, h2⟩]
    rfl
  exact this
instance isReduced_infiniteAdeleRing (F : Type) [Field F] [NumberField F] :
    IsReduced (InfiniteAdeleRing F) :=
  inferInstanceAs (IsReduced ((v : InfinitePlace F) → v.Completion))
instance isReduced_adeleRing (F : Type) [Field F] [NumberField F] :
    IsReduced (AdeleRing (𝓞 F) F) :=
  inferInstanceAs (IsReduced (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F))
end PI.UnipCocptD


