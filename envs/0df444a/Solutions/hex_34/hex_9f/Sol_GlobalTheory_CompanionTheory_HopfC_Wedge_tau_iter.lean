-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.Wedge.tau_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:41:59.851657+00:00
-- url     : https://prove2.me/submissions/cac9eb29-be1b-4c16-afe9-7cdf077ae40b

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
theorem _root_.solution (hτ : ∀ n x z, τ (n + 2) (L (n + 1) x z) = L (n + 1) x (τ (n + 1) z))
    {c : H 2} (hc : τ 2 c = c) (s : List (H 1)) : τ (s.length + 2) (iter L c s) = iter L c s := by
  induction s with
  | nil => exact hc
  | cons x xs ih =>
    show τ (xs.length + 1 + 2) (L (xs.length + 1 + 1) x (GlobalTheory.CompanionTheory.HopfC.Wedge.iter L c xs)) =
      L (xs.length + 1 + 1) x (GlobalTheory.CompanionTheory.HopfC.Wedge.iter L c xs)
    exact (hτ (xs.length + 1) x _).trans (congrArg (L (xs.length + 1 + 1) x) ih)
end GlobalTheory.CompanionTheory.HopfC.Wedge
