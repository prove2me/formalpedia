-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.emb_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T05:24:16.680479+00:00
-- url     : https://prove2.me/submissions/91b6066a-64b8-4e6e-b2d9-f2dae34d0649

import Definitions.hex_b9.hex_83.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowLine
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.ThKF0.Split
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
omit [Fintype κ]
theorem solution (t : ℝ) (w : V F κ × V F κ) : emb (t • w) = realAd F t • emb w := by
  have hinf : ∀ (t : ℝ) (a : mixedEmbedding.mixedSpace F), inf (t • a) = realAd F t * inf a := by
    intro t a
    refine Prod.ext ?_ ?_
    · change _ = (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (algebraMap ℝ _ t) *
        (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm a
      rw [← map_mul, ← Algebra.smul_def]; rfl
    · change (0 : Af F) = 0 * 0
      rw [mul_zero]
  exact Prod.ext (funext fun i => hinf t (w.1 i)) (funext fun i => hinf t (w.2 i))
