-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:03:37.528696+00:00
-- url     : https://prove2.me/submissions/fd32f3ba-48d0-4279-bc8d-fbc2c865c4f7

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Theorems.hex_d0.hex_75.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordRange
import Theorems.hex_a4.hex_01.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordLimProj
import Theorems.hex_c6.hex_65.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordLimBij
import Theorems.hex_e9.hex_c6.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_isOrdProj_ordProj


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
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {I : Ideal R}, OrdAdm M I → ∀ (U : Module.End R M), IsOrdProj I U (ordProj I U) ∧ LinearMap.range (ordProj I U) = ordPart U ∧ IsCompl (ordPart U) (nilPart I U) ∧ Set.BijOn U (ordPart U) (ordPart U) := by
  intro R _ M _ _ I h U
  haveI := h.complete
  obtain ⟨e, he⟩ := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordLimProj h U
  have h1 := isOrdProj_ordProj ⟨e, UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordLimBij U e he⟩
  obtain ⟨h2, -, h3⟩ := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordRange h1
  exact ⟨h1, h2, h3, by rw [← h2]; exact h1.bij⟩
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
