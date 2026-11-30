-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.Wedge.D_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:42:21.178876+00:00
-- url     : https://prove2.me/submissions/1aa178d0-0c18-4c03-80a0-eaa52f1a9714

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
theorem _root_.solution (hD : ∀ n l x z, D (n + 1) l (L (n + 1) x z) = l x • τ (n + 1) z - L n x (D n l z))
    {J : Type} (b : J → H 1) {T : Set J} {l : Module.Dual R (H 1)} (hl : ∀ j ∈ T, l (b j) = 0)
    (n : ℕ) {w : H (n + 1 + 1)} (hw : w ∈ M L b T (n + 1)) : D (n + 1) l w ∈ M L b T n := by
  have hle : GlobalTheory.CompanionTheory.HopfC.Wedge.M L b T (n + 1) ≤ (GlobalTheory.CompanionTheory.HopfC.Wedge.M L b T n).comap (D (n + 1) l) := by
    unfold GlobalTheory.CompanionTheory.HopfC.Wedge.M
    rw [Submodule.span_le]
    rintro w ⟨i, hi, z, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hD, hl i hi, zero_smul, zero_sub]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨i, hi, D n l z, rfl⟩)
  exact hle hw
end GlobalTheory.CompanionTheory.HopfC.Wedge
