-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.Wedge.M_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:41:52.514354+00:00
-- url     : https://prove2.me/submissions/0cab49f9-49fa-4bd9-be07-5e0b5f1f0485

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_f8.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.Wedge
variable {R : Type} [CommRing R] {H : ℕ → Type} [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
variable {L : ∀ n, H 1 →ₗ[R] H n →ₗ[R] H (n + 1)}
  {D : ∀ n, Module.Dual R (H 1) → H (n + 1) →ₗ[R] H n} {τ : ∀ n, H n →ₗ[R] H n}
namespace GlobalTheory.CompanionTheory.HopfC.Wedge
theorem _root_.solution {J : Type} (b : J → H 1) {T T' : Set J} (h : T ⊆ T') (n : ℕ) :
    M L b T n ≤ M L b T' n := by
  unfold GlobalTheory.CompanionTheory.HopfC.Wedge.M
  apply Submodule.span_mono
  rintro w ⟨i, hi, z, rfl⟩
  exact ⟨i, h hi, z, rfl⟩
end GlobalTheory.CompanionTheory.HopfC.Wedge
