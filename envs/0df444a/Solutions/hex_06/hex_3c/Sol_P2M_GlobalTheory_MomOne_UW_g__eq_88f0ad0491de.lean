-- Prove2me | solution 1 for P2M_GlobalTheory_MomOne_UW_g__eq_88f0ad0491de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:16:27.128812+00:00
-- url     : https://prove2.me/submissions/0369e702-ef27-4d8c-9fde-9a3ff8cc26d5

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Filter PeriodPair
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.UW
variable {q : ℕ} [Fact q.Prime] (M : Mdl q)
namespace GlobalTheory.MomOne.UW
theorem _root_.solution (h : M.Ok) : M.L.g₃ = M.c ^ 6 * ((-(M.ι.symm M.W.a₁ ^ 2 + 4 * M.ι.symm M.W.a₂) ^ 3 +
    36 * (M.ι.symm M.W.a₁ ^ 2 + 4 * M.ι.symm M.W.a₂) *
      (2 * M.ι.symm M.W.a₄ + M.ι.symm M.W.a₁ * M.ι.symm M.W.a₃) -
    216 * (M.ι.symm M.W.a₃ ^ 2 + 4 * M.ι.symm M.W.a₆)) / 216) := by
  obtain ⟨hc, -, -, -, -, -, -, -, h6⟩ := h
  have hc6 := congrArg M.ι.symm h6
  simp only [RingEquiv.symm_apply_apply, map_div₀, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, map_sub, map_add, map_mul, map_pow, map_ofNat, map_neg] at hc6
  have hc0 : M.c ^ 6 ≠ 0 := pow_ne_zero 6 hc
  field_simp at hc6 ⊢
  linear_combination -hc6
end GlobalTheory.MomOne.UW
