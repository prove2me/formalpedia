-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.eval_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:40:54.291701+00:00
-- url     : https://prove2.me/submissions/54e6c701-0a60-4d47-b9d5-b850d2bb42d0

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Tw
theorem _root_.solution (z : (Σ o, Tb ι o) → ℂ) (p : ℕ) :
    eval z (map (Int.castRingHom ℂ) (quad p : MRing (Tb ι))) =
      z ⟨none, (0 : Fin 2)⟩ ^ 2 + (p : ℂ) * z ⟨none, (1 : Fin 2)⟩ ^ 2 := by
  simp [quad, xN, yN]
end GlobalTheory.CompanionTheory.Ar.Tw
