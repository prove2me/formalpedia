-- Prove2me | solution 1 for GlobalTheory.ResSel.SpanOddPf.cob_of_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:50:36.504681+00:00
-- url     : https://prove2.me/submissions/a1ff12db-a543-4705-8f0b-e70b8e4d823b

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
theorem _root_.solution (ρ : G →* Matrix (Fin r) (Fin r) K) (L : Subgroup G) (z : G) (d : K) (hL : ∀ h ∈ L, ρ h = 1)
    (hz : ∀ g, g * z * g⁻¹ * z⁻¹ ∈ L) (hd : ρ z = d • (1 : Matrix (Fin r) (Fin r) K)) (hd1 : d ≠ 1)
    (c : G → Fin r → K) (hc : ∀ g h, c (g * h) = c g + ρ g *ᵥ c h) (h0 : ∀ h ∈ L, c h = 0) :
    ∃ m, ∀ g, c g = ρ g *ᵥ m - m := by
  refine ⟨(d - 1)⁻¹ • c z, fun g => ?_⟩
  have e : g * z = (g * z * g⁻¹ * z⁻¹) * (z * g) := by group
  have h1 := hc g z
  rw [e, hc, h0 _ (hz g), hL _ (hz g), hc, hd, one_mulVec, zero_add, smul_mulVec, one_mulVec] at h1
  have hu : d - 1 ≠ 0 := sub_ne_zero.2 hd1
  have h2 : (d - 1) • c g = ρ g *ᵥ c z - c z := by
    rw [sub_smul, one_smul]
    linear_combination (exp := 1) h1
  rw [mulVec_smul, ← smul_sub, ← h2, smul_smul, inv_mul_cancel₀ hu, one_smul]
end GlobalTheory.ResSel.SpanOddPf
