-- Prove2me | solution 1 for GlobalTheory.ResSel.SpanOddPf.coc_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:48:50.637129+00:00
-- url     : https://prove2.me/submissions/cc4c11cb-b830-4527-9fa6-ed7eb0c4f6e7

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_cc.hex_27.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_SkolemNoether
import Definitions.hex_6b.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_UnramifiedNoJump
import Definitions.hex_c0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleFormsSpanOddResidueChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ResSel GlobalTheory.ResSel.SpanOddPf
open Matrix
variable {G K : Type} [Group G] [Field K] {r : ℕ}
namespace GlobalTheory.ResSel.SpanOddPf
theorem _root_.solution (ρ : G →* Matrix (Fin r) (Fin r) K) (c : G → Fin r → K) (hc : ∀ g h, c (g * h) = c g + ρ g *ᵥ c h)
    (g h : G) (hh : ρ h = 1) : c (g * h * g⁻¹) = ρ g *ᵥ c h := by
  have h1 := hc (g * h * g⁻¹) g
  have h2 : ρ (g * h * g⁻¹) = 1 := by rw [map_mul, map_mul, hh, mul_one, ← map_mul, mul_inv_cancel, map_one]
  rw [inv_mul_cancel_right, hc, h2, one_mulVec] at h1
  linear_combination (exp := 1) -h1
end GlobalTheory.ResSel.SpanOddPf
