-- Prove2me | solution 1 for O3.runAnchor_acceptsBy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:21:34.819798+00:00
-- url     : https://prove2.me/submissions/00cad920-cc53-4c7c-a767-86153d64a83b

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
    (start extra : ℕ) (history : OracleTrace d)
    (hpass :
      let epoch := start + extra
      let D := anchorRadius cfg.G cfg.M₀ epoch
      let y := anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ epoch
      oracle.value y ≤ cfg.f₀ - cfg.G * D / 2) :
    ∃ result, runAnchor oracle cfg (extra + 1) start history = some result := by
  induction extra generalizing start history with
  | zero =>
      dsimp only at hpass
      simp only [Nat.add_zero] at hpass
      simp [runAnchor, hpass]
  | succ extra ih =>
      rw [runAnchor]
      let D := anchorRadius cfg.G cfg.M₀ start
      let y := anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ start
      by_cases hnow : oracle.value y ≤ cfg.f₀ - cfg.G * D / 2
      · dsimp only [D, y] at hnow
        simp [hnow]
      · dsimp only [D, y] at hnow
        simp only [hnow, ↓reduceIte]
        apply ih (start := start + 1)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpass
end O3
