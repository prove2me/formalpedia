-- Prove2me | solution 1 for O3.runAnchor_result_valid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:21:39.938741+00:00
-- url     : https://prove2.me/submissions/112865cf-31b3-4297-b038-07a03ab53da9

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d : ℕ} (oracle : PairOracle d) (cfg : AnchorConfig d)
    {fuel start : ℕ} {history : OracleTrace d} {result : AnchorResult d}
    (hrun : runAnchor oracle cfg fuel start history = some result) :
    result.acceptedScale = anchorScale cfg.M₀ result.epoch ∧
    result.acceptedRadius = anchorRadius cfg.G cfg.M₀ result.epoch ∧
    result.acceptedPoint =
      anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ result.epoch ∧
    oracle.value result.acceptedPoint ≤
      cfg.f₀ - cfg.G * result.acceptedRadius / 2 := by
  induction fuel generalizing start history with
  | zero => simp [runAnchor] at hrun
  | succ fuel ih =>
      rw [runAnchor] at hrun
      let D := anchorRadius cfg.G cfg.M₀ start
      let y := anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ start
      by_cases hnow : oracle.value y ≤ cfg.f₀ - cfg.G * D / 2
      · dsimp only [D, y] at hnow
        simp [hnow] at hrun
        subst result
        exact ⟨rfl, rfl, rfl, hnow⟩
      · dsimp only [D, y] at hnow
        simp only [hnow, ↓reduceIte] at hrun
        exact ih hrun
end O3
