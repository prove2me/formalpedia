-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_tendsto_top_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T16:55:25.550084+00:00
-- url     : https://prove2.me/submissions/442b0b04-36eb-455e-8769-5b4dbbacbf0d

import Theorems.hex_80.hex_12.Thm_BOLDSelect_Balance_gammaRate_tendsto_top
import Theorems.hex_30.hex_3b.Thm_BOLDSelect_Balance_assumption1_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hne : μx ≠ μy)
    (hμx : 0 < μx ∧ μx < 1) (hμy : 0 < μy ∧ μy < 1)
    (hNx : Tendsto (fun n => N n x) atTop atTop) (hNy : Tendsto (fun n => N n y) atTop atTop)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx)) (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    Tendsto (fun n => gammaRate Fam (N n) (θ n) x y) atTop (𝓝 ⊤) :=
  gammaRate_tendsto_top Fam (fun _ => 0) (fun _ => 1)
    (assumption1_bernoulli Fam hFam _ _ (fun _ => ⟨le_rfl, le_rfl⟩)) N θ x y μx μy hne
    ⟨hμx.1, hμx.2⟩ ⟨hμy.1, hμy.2⟩ hNx hNy hθx hθy


