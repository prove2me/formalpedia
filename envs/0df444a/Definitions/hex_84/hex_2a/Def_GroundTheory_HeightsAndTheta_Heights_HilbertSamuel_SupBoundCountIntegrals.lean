-- Prove2me | Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:21:05.249053+00:00
-- url     : https://prove2.me/theorems/842aa90e-f4b6-5a53-85ad-47156cf77700
-- title:
--   Sup Bound Count Integrals
-- statement:
--   Definitions and structural lemmas for Sup Bound Count Integrals, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountIntegrals.lean

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace SupBoundCount
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
def pairRe (A : HermLine ι) (n : ℕ) (f f' : MRing ι) (z : (Σ k, ι k) → ℂ) : ℝ :=
  ((eval z (map (Int.castRingHom ℂ) f)).re * (eval z (map (Int.castRingHom ℂ) f')).re +
    (eval z (map (Int.castRingHom ℂ) f)).im * (eval z (map (Int.castRingHom ℂ) f')).im) / A.h z ^ (2 * n)
def comb {r : ℕ} (f : Fin r → MRing ι) (a : Fin r → ℝ) (z : (Σ k, ι k) → ℂ) : ℂ :=
  ∑ k, (a k : ℂ) * eval z (map (Int.castRingHom ℂ) (f k))
end SupBoundCount
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


