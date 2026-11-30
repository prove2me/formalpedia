-- Prove2me | Definitions.hex_dc.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormBound
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:30:36.71151+00:00
-- url     : https://prove2.me/theorems/dc02d24a-01ec-55aa-9cc8-a0338905eeed
-- title:
--   Statements Fibre Norm Bound
-- statement:
--   Definitions and structural lemmas for Statements Fibre Norm Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsFibreNormBound.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
def FibreNormBound.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (A : HermLine ι) (df : K → ℕ) (f : MRing ι),
    IsArithVar (mCoordIdeal y) (D + 1) → Birational y → IsSmoothHerm A →
    IsMultiHomog f df → f ∉ mCoordIdeal y →
    ∃ (n c : ℕ) (B : ℝ) (G : MvPolynomial (Fin (D + 1)) ℤ)
      (Fib : (Fin (D + 1) → ℂ) → Finset ((Σ k, ι k) → ℂ)),
      1 ≤ n ∧ 1 ≤ B ∧ G ≠ 0 ∧
      (∀ ζ : Fin (D + 1) → ℂ, (∀ i, ‖ζ i‖ = 1) → eval ζ (map (Int.castRingHom ℂ) G) ≠ 0 →
        ∀ z ∈ Fib ζ, z ∈ mcPts (mCoordIdeal y) ∧ eval z (map (Int.castRingHom ℂ) f) ≠ 0) ∧
      ∀ τ : ℕ, ∀ u ∈ chartLatNm y A.a τ, u ≠ 0 →
        ∃ F : MvPolynomial (Fin (D + 1)) ℤ, F ≠ 0 ∧ (∀ i, F.degreeOf i ≤ c * (τ + 1)) ∧
          ∀ ζ : Fin (D + 1) → ℂ, (∀ i, ‖ζ i‖ = 1) → eval ζ (map (Int.castRingHom ℂ) G) ≠ 0 →
          ∀ M : ℝ, 0 ≤ M →
            (∀ z ∈ Fib ζ, ∃ (dg dh : K → ℕ) (g h : MRing ι), IsMultiHomog g dg ∧ IsMultiHomog h dh ∧
              (∀ k, (dg k : ℤ) = dh k + τ * A.a k) ∧ aeval y g = u * aeval y h ∧
              eval z (map (Int.castRingHom ℂ) h) ≠ 0 ∧
              ‖eval z (map (Int.castRingHom ℂ) g)‖ ≤
                M * A.h z ^ τ * ‖eval z (map (Int.castRingHom ℂ) h)‖) →
            ‖eval ζ (map (Int.castRingHom ℂ) F)‖ ≤ B ^ (τ + 1) * M ^ n
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


