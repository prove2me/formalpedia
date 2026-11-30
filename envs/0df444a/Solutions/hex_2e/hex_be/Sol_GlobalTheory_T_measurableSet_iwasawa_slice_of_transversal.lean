-- Prove2me | solution 1 for GlobalTheory.T.measurableSet_iwasawa_slice_of_transversal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:19:51.83428+00:00
-- url     : https://prove2.me/submissions/526fa50c-dc0f-4d25-8525-ec89bb1b0240

import Mathlib
import Definitions.hex_4e.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetIwasawaSliceOfTransversal
import Definitions.hex_c9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetIwasawaSliceOfTransversalStatement
import Theorems.hex_06.hex_68.Thm_GlobalTheory_exists_measurableSet_slice_of_transversal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G] (N M K : Subgroup G) (σ : G → G), MeasurableSet (N : Set G) → MeasurableSet (M : Set G) → MeasurableSet (K : Set G) → Measurable σ → (∀ x, σ x * x⁻¹ ∈ K ⊓ M) → (∀ l ∈ K ⊓ M, ∀ x, σ (l * x) = σ x) → (∀ m ∈ M, ∀ u ∈ N, m * u * m⁻¹ ∈ N) → (∀ u ∈ N, ∀ m ∈ M, u * m ∈ K → u = 1) → ∀ DN DM : Set G, MeasurableSet DN → MeasurableSet DM → ∃ D : Set G, MeasurableSet D ∧ ∀ u ∈ N, ∀ m ∈ M, ∀ k ∈ K, (u * m * k ∈ D ↔ u ∈ DN ∧ m * (k * (σ k)⁻¹) ∈ DM) := by
  first | exact @GlobalTheory.exists_measurableSet_slice_of_transversal | exact GlobalTheory.exists_measurableSet_slice_of_transversal | (intros; apply GlobalTheory.exists_measurableSet_slice_of_transversal <;> assumption)
end _root_.GlobalTheory.T
