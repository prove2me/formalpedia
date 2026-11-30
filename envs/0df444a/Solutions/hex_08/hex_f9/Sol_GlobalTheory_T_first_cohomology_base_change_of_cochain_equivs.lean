-- Prove2me | solution 1 for GlobalTheory.T.first_cohomology_base_change_of_cochain_equivs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T22:40:08.384883+00:00
-- url     : https://prove2.me/submissions/40e77e52-aa5f-410f-9259-53ad6282d37b

import Mathlib
import Definitions.hex_04.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyBaseChangeOfCochainEquivs
import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_45.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstCohomologyBaseChangeOfCochainEquivsStatement
import Theorems.hex_a4.hex_dd.Thm_GlobalTheory_CompanionTheory_PerfectFirstCohomologyBaseChange_h1_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R R' C : Type) [CommRing R] [CommRing R'] [Algebra R R'] [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R) (F' : C ⥤ CommAlgCat.{0} R') (m : BC F F') (E₀ : R' ⊗[R] C0 F ≃ₗ[R'] C0 F') (E₁ : R' ⊗[R] C1 F ≃ₗ[R'] C1 F') (E₂ : R' ⊗[R] C2 F ≃ₗ[R'] C2 F'), (∀ c, E₁ (1 ⊗ₜ c) = fun T T' φ ↦ m.α T' (c T T' φ)) → (∀ x, E₁ ((d0 F).baseChange R' x) = d0 F' (E₀ x)) → (∀ x, E₂ ((d1 F).baseChange R' x) = d1 F' (E₁ x)) → (∀ x : R' ⊗[R] C1 F, (d1 F).lTensor R' x = 0 → ∃ (t : R' ⊗[R] Z1 F) (y : R' ⊗[R] C0 F), (Z1 F).subtype.lTensor R' t + (d0 F).lTensor R' y = x) → (∀ (t : R' ⊗[R] Z1 F) (y : R' ⊗[R] C0 F), (Z1 F).subtype.lTensor R' t = (d0 F).lTensor R' y → ∃ y' : R' ⊗[R] C0 F, ((d0 F).codRestrict (Z1 F) (commAlgFunctorCoboundaryZero_mem_cocyclesOne F)).lTensor R' y' = t) → ∃ e : R' ⊗[R] H1 F ≃ₗ[R'] H1 F', ∀ c, e (1 ⊗ₜ c) = m.coef.pull1 c := by
  first | exact @GlobalTheory.CompanionTheory.PerfectFirstCohomologyBaseChange.h1_baseChange | exact GlobalTheory.CompanionTheory.PerfectFirstCohomologyBaseChange.h1_baseChange | (intros; apply GlobalTheory.CompanionTheory.PerfectFirstCohomologyBaseChange.h1_baseChange <;> assumption)
end _root_.GlobalTheory.T
