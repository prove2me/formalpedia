-- Prove2me | Definitions.hex_12.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicallyIndependentCoords
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicallyIndependentCoords
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:49:22.306148+00:00
-- url     : https://prove2.me/theorems/12057dfc-1cbf-5a29-9601-2f90ad7be38e
-- title:
--   Algebraically Independent Coords
-- statement:
--   Definitions and structural lemmas for Algebraically Independent Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraicallyIndependentCoords.lean

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHomogeneousIdealOfEvalZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace GlobalTheory.CompanionTheory.GeoAlgInd
open MvPolynomial
def shiftE {d : ℕ} (D : ℕ) (α : Fin d →₀ ℕ) : Fin (d + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons (D - α.degree) α : Fin (d + 1) → ℕ)
def homogP {K : Type} [Field K] {d : ℕ} (D : ℕ) (P : MvPolynomial (Fin d) K) : MvPolynomial (Fin (d + 1)) K :=
  ∑ α ∈ P.support, monomial (shiftE D α) (coeff α P)
section Scalars
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
end Scalars
abbrev cst {K : Type} [Field K] {N : ℕ} (g : MvPolynomial (Fin (N + 1)) K) :
    K →+* HomogeneousLocalization.Away (grK K N) g :=
  (HomogeneousLocalization.fromZeroRingHom (grK K N) _).comp (algebraMap K (grK K N 0))
def tau {K : Type} [Field K] {N e d : ℕ} (y : Fin (d + 1) → MvPolynomial (Fin (N + 1)) K)
    (hy : ∀ k, (y k).IsHomogeneous e) (k : Fin d) : HomogeneousLocalization.Away (grK K N) (y 0) :=
  HomogeneousLocalization.Away.mk _ ((mem_homogeneousSubmodule e (y 0)).2 (hy 0)) 1 (y k.succ)
    (by simpa using (mem_homogeneousSubmodule e (y k.succ)).2 (hy k.succ))
def tauL {K : Type} [Field K] {N e d : ℕ} (y : Fin (d + 1) → MvPolynomial (Fin (N + 1)) K)
    (hy : ∀ k, (y k).IsHomogeneous e) (k : Fin d) : Localization (Submonoid.powers (y 0)) :=
  (tau y hy k).val
end GlobalTheory.CompanionTheory.GeoAlgInd


