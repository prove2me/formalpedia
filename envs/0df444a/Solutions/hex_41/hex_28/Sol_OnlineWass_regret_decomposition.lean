-- Prove2me | solution 1 for OnlineWass.regret_decomposition
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T04:42:23.696911+00:00
-- url     : https://prove2.me/submissions/e75e3e18-133b-409e-bd0d-f1da3ef7f51f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_33.hex_98.Def_OnlineWass_Model
import Definitions.hex_f3.hex_d2.Def_OnlineWass_dual
import Definitions.hex_d8.hex_3f.Def_OnlineWass_igd
import Definitions.hex_4b.hex_36.Def_OnlineWass_benchmarks
import Theorems.hex_03.hex_fb.Thm_OnlineWass_proposition_1_bound
import Theorems.hex_e2.hex_77.Thm_OnlineWass_reward_gap
import Theorems.hex_98.hex_ef.Thm_OnlineWass_regret_wellDefined

open MeasureTheory

open OnlineWass

theorem solution {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (q : ℝ) (hA : Assumption1 M q) (hρ : DistEqRho M)
    (hf0 : ∀ θ, 0 ≤ M.f 0 θ) (hT : 0 < T) (c : Fin m → ℝ) (hc : 0 ≤ c) (γ : Fin T → Fin m → ℝ)
    (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (hsel : IsTieBreak M sel)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (p : Fin m → ℝ) (hp : 0 ≤ p) :
    ∫ H, offlineValue M c H ∂Measure.pi P - ∫ H, onlineReward M sel γ c H ∂Measure.pi P ≤
        dual M c P p - ∫ H, onlineReward M sel γ c H ∂Measure.pi P ∧
      dual M c P p - ∫ H, onlineReward M sel γ c H ∂Measure.pi P ≤
        dual M c P p - ∫ H, virtualReward M sel γ H ∂Measure.pi P +
          q * ∫ H, overshoot M sel γ c H ∂Measure.pi P := by
  have hwd := (proposition_1_bound M hA.toAssumption1ab hρ hT c hc P p hp).2.1
  obtain ⟨_, hint_on, hint_virt, hint_over⟩ :=
    regret_wellDefined M hA.toAssumption1ab hρ hT c hc γ sel hsel P
  have hgap : ∫ H, virtualReward M sel γ H ∂Measure.pi P -
      ∫ H, onlineReward M sel γ c H ∂Measure.pi P ≤
      q * ∫ H, overshoot M sel γ c H ∂Measure.pi P := by
    have hpt : ∀ H : Fin T → Θ,
        virtualReward M sel γ H - onlineReward M sel γ c H ≤ q * overshoot M sel γ c H := fun H =>
      let ⟨h1, h2⟩ := reward_gap M q hA hf0 c hc γ sel hsel H
      h1.trans h2
    have hle := integral_mono (hint_virt.sub hint_on) (hint_over.const_mul q) hpt
    dsimp only [Pi.sub_apply] at hle
    rwa [integral_sub hint_virt hint_on, integral_const_mul] at hle
  exact ⟨by linarith, by linarith⟩
