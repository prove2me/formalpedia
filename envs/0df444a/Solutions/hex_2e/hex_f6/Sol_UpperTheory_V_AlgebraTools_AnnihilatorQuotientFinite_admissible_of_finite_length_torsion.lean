-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.admissible_of_finite_length_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:36:22.299017+00:00
-- url     : https://prove2.me/submissions/b91f8ba3-6cda-40dd-83ed-b9bf95d334ac

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
theorem _root_.solution :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] (I : Ideal R) (r : ℕ), IsFiniteLength R M → (I ^ r • ⊤ : Submodule R M) = ⊥ → OrdAdm M I := by
  intro R _ M _ _ I r hM hr
  have h0 : ∀ n, r ≤ n → (I ^ n • ⊤ : Submodule R M) = ⊥ := fun n hn =>
    eq_bot_iff.2 (hr ▸ Submodule.smul_mono (Ideal.pow_le_pow_right hn) le_rfl)
  refine ⟨{ haus' := fun x hx => ?_, prec' := fun f hf => ⟨f r, fun n => ?_⟩ },
    fun k => hM.of_surjective (Submodule.mkQ_surjective _)⟩
  · have := hx r
    rwa [hr, SModEq.bot] at this
  · rcases le_total n r with h | h
    · exact hf h
    · have := hf h
      rw [hr, SModEq.bot] at this
      rw [this]
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
