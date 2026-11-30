-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Unram.integral_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:19:04.840274+00:00
-- url     : https://prove2.me/submissions/24e54709-d3f7-4317-bccb-754e88ee0d75

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_e3.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDictionaryPartB
import Theorems.hex_01.hex_61.Thm_GroundTheory_LocalField_finrank_integer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Unram
variable (k E : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E]
namespace GlobalTheory.CompanionTheory.Unram
theorem _root_.solution
    (hint : ∀ a : k, algebraMap k E a ∈ intO E ↔ a ∈ intO k) :
    ∃ b : Module.Basis (Fin (Module.finrank k E)) k E, (∀ i, b i ∈ intO E) ∧
      ∀ x : E, x ∈ intO E ↔ ∀ i, b.repr x i ∈ intO k := by
  haveI := GroundTheory.LocalField.free_integer k E
  haveI := GroundTheory.LocalField.finite_integer k E
  haveI := GroundTheory.LocalField.isIntegralClosure k E
  haveI : IsLocalization (Algebra.algebraMapSubmonoid 𝒪[E] (nonZeroDivisors 𝒪[k])) E :=
    IsIntegralClosure.isLocalization 𝒪[k] k E 𝒪[E]
  let bO := Module.finBasisOfFinrankEq 𝒪[k] 𝒪[E] (GroundTheory.LocalField.finrank_integer k E)
  let b := bO.localizationLocalization k (nonZeroDivisors 𝒪[k]) E
  have hb : ∀ i, b i = ((bO i : 𝒪[E]) : E) := fun i => Module.Basis.localizationLocalization_apply _ _ _ _ _
  refine ⟨b, fun i => by rw [hb]; exact (bO i).2, fun x => ⟨fun hx i => ?_, fun h => ?_⟩⟩
  · have hx' : x = algebraMap 𝒪[E] E ⟨x, hx⟩ := rfl
    rw [hx', Module.Basis.localizationLocalization_repr_algebraMap]
    exact (bO.repr ⟨x, hx⟩ i).2
  · rw [← b.sum_repr x]
    refine Subring.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def, hb]
    exact Subring.mul_mem _ ((hint _).mpr (h i)) (bO i).2
end GlobalTheory.CompanionTheory.Unram
