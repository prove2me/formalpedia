-- Prove2me | solution 1 for O3.anchor_of_cap_acceptance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:54:54.733297+00:00
-- url     : https://prove2.me/submissions/9b27e0ac-f72a-43e9-8edc-2e6a31e7b523

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Theorems.hex_c8.hex_f8.Thm_O3_anchorAccepted_radius
import Theorems.hex_49.hex_ec.Thm_O3_anchorScale_mono
import Theorems.hex_66.hex_6d.Thm_O3_anchorScaleCap_lt_two_mul
import Theorems.hex_3d.hex_a1.Thm_O3_runAnchor_acceptsBy
import Theorems.hex_0c.hex_ce.Thm_O3_runAnchor_result_valid
import Theorems.hex_26.hex_50.Thm_O3_runAnchor_traceExact
import Theorems.hex_1d.hex_4d.Thm_O3_runAnchor_epoch_lt
import Theorems.hex_a3.hex_c1.Thm_O3_runAnchor_callCount_le
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_59.hex_a5.Thm_O3_traceExact_nil
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d : ℕ} {p L R : ℝ} (hp : 1 < p)
    (oracle : PairOracle d) (cfg : AnchorConfig d)
    (hM₀ : 0 < cfg.M₀) (hM₀L : cfg.M₀ ≤ L)
    (hbase : cfg.f₀ = oracle.value cfg.x₀)
    (hconv : FirstOrderConvex oracle.value oracle.gradient)
    (xstar : Vec d) (hmin : ∀ x, oracle.value xstar ≤ oracle.value x)
    (hG : cfg.G = lpNorm (conjugateExponent p) (oracle.gradient cfg.x₀))
    (hGpos : 0 < cfg.G) (hR : lpNorm p (xstar - cfg.x₀) ≤ R)
    (hcapPass :
      let cap := anchorScaleCap cfg.M₀ L hM₀
      let D := anchorRadius cfg.G cfg.M₀ cap
      let y := anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ cap
      oracle.value y ≤ cfg.f₀ - cfg.G * D / 2) :
    ∃ result,
      runAnchor oracle cfg (anchorScaleCap cfg.M₀ L hM₀ + 1) 0 [] = some result ∧
      result.acceptedScale < 2 * L ∧
      result.acceptedRadius ≤ 2 * R ∧
      result.observations.length ≤ anchorScaleCap cfg.M₀ L hM₀ + 1 ∧
      TraceExact oracle result.observations := by
  let cap := anchorScaleCap cfg.M₀ L hM₀
  obtain ⟨result, hrun⟩ := runAnchor_acceptsBy oracle cfg 0 cap [] (by simpa [cap] using hcapPass)
  have hvalid := runAnchor_result_valid oracle cfg hrun
  have hepoch : result.epoch ≤ cap := by
    have := runAnchor_epoch_lt oracle cfg hrun
    omega
  have hscaleMono : anchorScale cfg.M₀ result.epoch ≤ anchorScale cfg.M₀ cap :=
    anchorScale_mono hM₀.le hepoch
  have hscaleCap : anchorScale cfg.M₀ cap < 2 * L := by
    simpa [cap] using anchorScaleCap_lt_two_mul hM₀ hM₀L
  have haccept : AnchorTest oracle.value cfg.x₀ cfg.G result.acceptedRadius
      result.acceptedPoint := by
    rw [AnchorTest, ← hbase]
    exact hvalid.2.2.2
  have hradius : result.acceptedRadius ≤ 2 * R :=
    anchorAccepted_radius hp hconv hmin hG hGpos hR haccept
  refine ⟨result, ?_, ?_, hradius, ?_, ?_⟩
  · simpa [cap] using hrun
  · rw [hvalid.1]
    exact hscaleMono.trans_lt hscaleCap
  · simpa [cap] using runAnchor_callCount_le oracle cfg hrun
  · exact runAnchor_traceExact oracle cfg (traceExact_nil oracle) hrun
end O3
