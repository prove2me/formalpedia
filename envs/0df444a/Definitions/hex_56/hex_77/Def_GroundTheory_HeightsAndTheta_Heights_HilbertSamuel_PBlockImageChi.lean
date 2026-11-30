-- Prove2me | Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageChi
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageChi
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:10:46.021428+00:00
-- url     : https://prove2.me/theorems/5677a526-a5fc-5bf6-af0f-8271e906fbc1
-- title:
--   PBlock Image Chi
-- statement:
--   Definitions and structural lemmas for PBlock Image Chi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageChi.lean

import Mathlib
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace BlockImageChi
section Forms
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}
def blockSubst (k₀ : K) (N : Matrix (ι k₀) (Ix (Fin r)) ℤ) : (Σ k, ι k) → MvPolynomial (Ix (Fin r)) ℤ :=
  fun p => if h : p.1 = k₀ then ∑ j, C (N (h ▸ p.2) j) * X j else 0
def fwd (k₀ : K) (N : Matrix (ι k₀) (Ix (Fin r)) ℤ) : MRing ι →ₐ[ℤ] MvPolynomial (Ix (Fin r)) ℤ :=
  bind₁ (blockSubst k₀ N)
def fwdQ (k₀ : K) (N : Matrix (ι k₀) (Ix (Fin r)) ℤ) :
    MvPolynomial (Σ k, ι k) ℚ →ₐ[ℚ] MvPolynomial (Ix (Fin r)) ℚ :=
  bind₁ fun p => map (Int.castRingHom ℚ) (blockSubst k₀ N p)
def back (k₀ : K) (M : Matrix (Ix (Fin r)) (ι k₀) ℤ) : MvPolynomial (Ix (Fin r)) ℤ →ₐ[ℤ] MRing ι :=
  bind₁ (blockForms k₀ M)
def backQ (k₀ : K) (M : Matrix (Ix (Fin r)) (ι k₀) ℤ) :
    MvPolynomial (Ix (Fin r)) ℚ →ₐ[ℚ] MvPolynomial (Σ k, ι k) ℚ :=
  bind₁ fun j => map (Int.castRingHom ℚ) (blockForms k₀ M j)
def wB : (Σ k, ι k) → (K → ℕ) := fun p => Pi.single p.1 1
end Forms
section Values
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}
  {Ω : Type} [Field Ω] [CharZero Ω]
variable {y : (Σ k, ι k) → Ω} {k₀ : K} {M : Matrix (Ix (Fin r)) (ι k₀) ℤ} {N : Matrix (ι k₀) (Ix (Fin r)) ℤ}
  {x : Ix (Fin r) → Ω}
end Values
section Points
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
end Points
section Gram
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω]
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}
end Gram
end BlockImageChi
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


