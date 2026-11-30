-- Prove2me | solution 1 for P2M_GlobalTheory_MomOne_UW_g__eq_fd841f1df521
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:52:48.247205+00:00
-- url     : https://prove2.me/submissions/51849987-8669-4907-9504-1b254e33d764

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
theorem _root_.solution (h : M.Ok) : M.L.g₂ = M.c ^ 4 * (((M.ι.symm M.W.a₁ ^ 2 + 4 * M.ι.symm M.W.a₂) ^ 2 -
    24 * (2 * M.ι.symm M.W.a₄ + M.ι.symm M.W.a₁ * M.ι.symm M.W.a₃)) / 12) := by
  obtain ⟨hc, -, -, -, -, -, -, h4, -⟩ := h
  have hc4 := congrArg M.ι.symm h4
  simp only [RingEquiv.symm_apply_apply, map_div₀, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, map_sub, map_add, map_mul, map_pow, map_ofNat] at hc4
  have hc0 : M.c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  field_simp at hc4 ⊢
  linear_combination -hc4
end GlobalTheory.MomOne.UW
