-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.segre_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:40:49.777996+00:00
-- url     : https://prove2.me/submissions/15580bca-e4ea-4cb7-b2b9-edd4d8d053da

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
theorem _root_.solution (z : (Σ k, ι k) → ℂ) (v : Fin 2 → ℂ) :
    segre (glue z v) = embL v (segre z) := by
  funext J
  show ∏ o, glue z v ⟨o, J o⟩ = (∏ k, z ⟨k, J (some k)⟩) * v (J none)
  rw [Fintype.prod_option, mul_comm]
  rfl
end GlobalTheory.CompanionTheory.Ar.Tw
