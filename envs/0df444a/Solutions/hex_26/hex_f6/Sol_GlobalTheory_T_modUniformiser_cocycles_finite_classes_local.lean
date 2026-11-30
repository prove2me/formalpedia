-- Prove2me | solution 1 for GlobalTheory.T.modUniformiser_cocycles_finite_classes_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:38:58.967466+00:00
-- url     : https://prove2.me/submissions/3c627a09-878d-49e2-82d7-a227a8bef542

import Mathlib
import Definitions.hex_f8.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModUniformiserCocyclesFiniteClassesLocal
import Mathlib
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_3b.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1H2Local
import Definitions.hex_b9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModUniformiserCocyclesFiniteClassesLocalStatement
import Theorems.hex_90.hex_d2.Thm_GlobalTheory_modpi_cocycles_finite_classes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Formalism.GaloisCohomology.LocalTateDualityK → ∀ {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}, FiniteDimensional ℚ_[p] K → ∀ {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul O M] [CompactSpace M] {G : Type} [Group G] [TopologicalSpace G] (i : G ≃ₜ* Formalism.GaloisCohomology.GK p K) (ρ : Representation O G M), ContAction ρ → ∀ (ϖ : O), (p : O) ∈ Ideal.span {ϖ} → IsOpen (LinearMap.range (LinearMap.lsmul O M ϖ) : Set M) → ∃ s : Finset (Z1 ρ), ∀ c : Z1 ρ, ∃ i ∈ s, ∃ x : M, ∀ g, (c : G → M) g - (i : G → M) g - (ρ g x - x) ∈ LinearMap.range (LinearMap.lsmul O M ϖ) := by
  first | exact @GlobalTheory.modpi_cocycles_finite_classes | exact GlobalTheory.modpi_cocycles_finite_classes | (intros; apply GlobalTheory.modpi_cocycles_finite_classes <;> assumption)
end _root_.GlobalTheory.T
