-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.SheetD.second_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:32:05.684958+00:00
-- url     : https://prove2.me/submissions/541dd8a9-e49b-436c-b1be-310c13ac5aae

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_00.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistHeightIntegralDecomposition
import Theorems.hex_a5.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_Tw_SheetD_quad_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw GlobalTheory.CompanionTheory.Ar.Tw.SheetD
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar.Tw
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Tw.SheetD
theorem _root_.solution {p : ℕ} (hp : p ≠ 0) {Q : Ideal (MRing ι)} {u : (Σ o, Tb ι o) → ℂ}
    (hu : u ∈ mcPts (twist p Q)) : u ⟨none, (1 : Fin 2)⟩ ≠ 0 := by
  intro h0
  have h1 := quad_eq_zero hu
  rw [h0] at h1
  have h2 : u ⟨none, (0 : Fin 2)⟩ = 0 := by simpa using h1
  obtain ⟨i, hi⟩ := hu.1 none
  refine hi ?_
  have hi' : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by
    have : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    exact this i
  rcases hi' with rfl | rfl
  · exact h2
  · exact h0
end GlobalTheory.CompanionTheory.Ar.Tw.SheetD
