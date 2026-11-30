-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.TorusSpan.inner_rho_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:43:27.515533+00:00
-- url     : https://prove2.me/submissions/cbd29501-f221-4a42-98c8-6f01959b25b9

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
import Definitions.hex_5f.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightSpacesSpan
import Theorems.hex_ba.hex_80.Thm_GlobalTheory_CompanionTheory_RealCount_TorusSpan_inner_rho
import Theorems.hex_da.hex_86.Thm_GlobalTheory_CompanionTheory_RealCount_TorusSpan_rho_inv_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.TorusSpan
open PositivityTheory.RgBcC Module.End
variable {n : ℕ}
variable (E : KMod n)
namespace GlobalTheory.CompanionTheory.RealCount.TorusSpan
theorem _root_.solution (k : Matrix.unitaryGroup (Fin n) ℂ) (x y : E.V) :
    ⟪E.ρ k x, y⟫_ℂ = ⟪x, E.ρ k⁻¹ y⟫_ℂ := by
  conv_lhs => rw [← rho_inv_apply E k y]
  exact inner_rho E k x _
end GlobalTheory.CompanionTheory.RealCount.TorusSpan
