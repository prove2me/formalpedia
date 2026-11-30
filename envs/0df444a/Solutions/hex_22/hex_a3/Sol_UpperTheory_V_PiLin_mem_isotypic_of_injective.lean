-- Prove2me | solution 1 for UpperTheory.V.PiLin.mem_isotypic_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:28:55.172922+00:00
-- url     : https://prove2.me/submissions/2f5a14df-eb4d-4e3c-bf4b-5935d266e877

import Mathlib
import Definitions.hex_a0.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_MemIsotypicOfInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.PiLin
namespace UpperTheory.V.PiLin
theorem _root_.solution {R S Y V : Type} [Ring R] [AddCommGroup S] [Module R S] [AddCommGroup Y] [Module R Y]
    [AddCommGroup V] [Module R V] [IsSimpleModule R S] (j : Y →ₗ[R] V) (hj : Function.Injective j)
    (h : ∀ y, j y ∈ isotypicComponent R V S) : isotypicComponent R Y S = ⊤ := by
  classical
  have hf : Function.Injective (j.codRestrict (isotypicComponent R V S) h) :=
    fun a b hab => hj (congrArg Subtype.val hab)
  have hiso : IsIsotypicOfType R Y S :=
    (IsIsotypicOfType.isotypicComponent R V S).of_injective _ hf
  have : IsSemisimpleModule R Y := IsSemisimpleModule.of_injective _ hf
  rw [eq_top_iff, ← IsSemisimpleModule.sSup_simples_eq_top]
  refine sSup_le fun m hm => ?_
  have : IsSimpleModule R m := hm
  exact le_sSup (hiso m)
end UpperTheory.V.PiLin
