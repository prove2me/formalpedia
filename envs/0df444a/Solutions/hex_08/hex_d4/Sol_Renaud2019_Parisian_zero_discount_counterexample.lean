-- Prove2me | solution 1 for Renaud2019.Parisian.zero_discount_counterexample
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:01:36.401867+00:00
-- url     : https://prove2.me/submissions/2571a091-a378-4ec2-b228-a3edce98b24c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d1.hex_d2.Thm_Renaud2019_Parisian_proposition1
import Theorems.hex_6f.hex_5a.Thm_Renaud2019_Parisian_Bridges_secondScaleBasic
import Theorems.hex_0f.hex_ce.Thm_Renaud2019_Parisian_Bridges_exponentialClaimsScale
import Theorems.hex_9f.hex_0a.Thm_Renaud2019_Parisian_Bridges_exponentialClaimsTiltedSlope
import Theorems.hex_eb.hex_3c.Thm_Renaud2019_Parisian_Bridges_exponentialClaimsLogConvex
import Theorems.hex_7b.hex_52.Thm_Renaud2019_Parisian_Bridges_zeroDiscountInfiniteBarrier

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p : ℝ) (hp : 0 < p)
    (d lam mu : ℝ) (hmodel : ExponentialClaims L d lam mu)
    (W : ℝ → ℝ) (hW : IsScaleFunction L 0 W) :
    LogConvexTail L ∧ (∀ b ≥ 0, actualBarrierValue L p 0 b 0 < ⊤) ∧
    (⨆ (b : ℝ) (_ : 0 ≤ b), actualBarrierValue L p 0 b 0) = ⊤ ∧
    optimalValue L p 0 0 = ⊤ ∧
    ¬ ∃ b : ℝ, IsOptimalBarrier L p 0 b := by
  let k := mu-lam/d
  let θ := phi L (p+0)
  let Z := parisianScale L p 0 W
  let g := parisianDeriv L p 0 W
  have hd : 0 < d := hmodel.1
  have hl : 0 < lam := hmodel.2.1
  have hk : 0 < k := sub_pos.mpr ((div_lt_iff₀ hd).mpr (by simpa [mul_comm] using hmodel.2.2.2.1))
  have hWf : ∀ x ≥ 0, W x = mu/(d*k)-lam/(d^2*k)*Real.exp (-k*x) :=
    Bridges.exponentialClaimsScale L d lam mu hmodel W hW
  obtain ⟨hθ, _, _, hneg, hz, _⟩ := Bridges.secondScaleBasic L hL p 0 hp le_rfl W hW
  have hZ0 : Z 0 = 1 := by simpa [Z, θ] using hneg 0 le_rfl
  obtain ⟨_, hg, hlim⟩ := Bridges.exponentialClaimsTiltedSlope p θ k
    (mu/(d*k)) (lam/(d^2*k)) hp hθ hk (by positivity) W Z hWf hz
  refine ⟨Bridges.exponentialClaimsLogConvex L d lam mu hmodel, ?_⟩
  apply Bridges.zeroDiscountInfiniteBarrier L p g hg hlim
  intro b hb
  obtain ⟨hadm, hval⟩ := proposition1 L hL p 0 hp le_rfl W hW b 0 hb
  refine ⟨hadm, ?_⟩
  simpa only [barrierProfile, if_pos hb, ← show Z 0 = parisianScale L p 0 W 0 from rfl, hZ0, g] using hval
