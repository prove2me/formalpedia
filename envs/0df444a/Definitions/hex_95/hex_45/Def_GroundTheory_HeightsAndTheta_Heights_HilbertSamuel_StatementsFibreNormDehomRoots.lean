-- Prove2me | Definitions.hex_95.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormDehomRoots
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormDehomRoots
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:03:36.418468+00:00
-- url     : https://prove2.me/theorems/95453884-bcea-5060-85be-a8595cc95865
-- title:
--   Statements Fibre Norm Dehom Roots
-- statement:
--   Definitions and structural lemmas for Statements Fibre Norm Dehom Roots, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsFibreNormDehomRoots.lean

import Mathlib
import Definitions.hex_56.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormDehomIntegral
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
def FibreNormDehomRoots.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [CharZero Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (e : K → ℕ) (L : Fin (D + 1) → MRing ι) (q : ℕ),
    IsArithVar (mCoordIdeal y) (D + 1) → Birational y →
    (∀ k, 1 ≤ e k) → (∀ j, IsMultiHomog (L j) e) →
    (∀ z ∈ mcPts (mCoordIdeal y), ∃ j, eval z (map (Int.castRingHom ℂ) (L j)) ≠ 0) →
    ∀ τ : ℕ, ∀ s ∈ chartLatNm y (fun k => ((q * e k : ℕ) : ℤ)) τ, ∀ (j : Fin (D + 1))
      (c : ℕ → MvPolynomial (Fin (D + 1)) ℚ), IsDehomNormForms y L j (q * τ) s c →
        ∀ ζ : Fin (D + 1) → ℂ, ζ ≠ 0 → ∀ w : ℂ,
          ∑ i ∈ Finset.range (Module.finrank (pullField y L) Ω + 1),
            eval ζ (map (algebraMap ℚ ℂ) (c i)) * w ^ (Module.finrank (pullField y L) Ω - i) = 0 →
          ∃ z ∈ mcPts (mCoordIdeal y), ∃ t : ℂ, t ≠ 0 ∧
            (∀ j, eval z (map (Int.castRingHom ℂ) (L j)) = t * ζ j) ∧
            ∀ (dg dh : K → ℕ) (g h : MRing ι), IsMultiHomog g dg → IsMultiHomog h dh →
              (∀ k, dg k = dh k + τ * (q * e k)) → aeval y g = s * aeval y h →
              eval z (map (Int.castRingHom ℂ) h) ≠ 0 →
              eval z (map (Int.castRingHom ℂ) g) = w * t ^ (q * τ) * eval z (map (Int.castRingHom ℂ) h)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


