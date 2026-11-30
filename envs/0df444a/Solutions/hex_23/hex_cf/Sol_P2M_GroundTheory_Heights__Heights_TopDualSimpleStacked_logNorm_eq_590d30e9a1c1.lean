-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_logNorm_eq_590d30e9a1c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:20:56.468811+00:00
-- url     : https://prove2.me/submissions/6557ca45-a7a5-42a0-b7c3-16afe09a4b96

import Mathlib
import Definitions.hex_69.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualTopSimpleStacked
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_0a.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassFibreDegree
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_09.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ChangeOfModel
import Definitions.hex_59.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLineSemipositive
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_f4.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassArithVar
import Definitions.hex_04.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineSmooth
import Definitions.hex_dd.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopSimpleStacked
import Theorems.hex_07.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_exists_scalar_ad29127351fb
import Theorems.hex_f5.hex_60.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_dualLine_h_stacked_90485ddb1336
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_af.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_AI_I4_isBlockMap_inl
import Theorems.hex_f9.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I4_isBlockMap_inr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.TopDualSimpleStacked
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
open IndefiniteRowSideFullHecke.Inter
namespace GroundTheory.Heights₂.Heights.TopDualSimpleStacked
theorem _root_.solution {F F' : HermLattice K i} {b : Module.Basis T ℤ (dualLattice F)}
    (hb : Function.Bijective (Matrix.mulVecLin (dualEmbMatrix b)))
    {b' : Module.Basis T ℤ (dualLattice F')} (hb' : Function.Bijective (Matrix.mulVecLin (dualEmbMatrix b')))
    {a : T → ℤ} (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (ha : ∀ t, a t ≠ 0) (t : T)
    {z : (Σ k, stackedBlocks T k) → ℂ} (hz : z ∈ mcPts (stackedGraph b' a)) :
    logNorm (pullHerm (isBlockMap_inr (ι := dualBlocks T)) (dualLine F.withStdMetric b hb)) (graphSecond t) z =
      logNorm (pullHerm (isBlockMap_inl (ι₂ := dualBlocks T)) (dualLine F'.withStdMetric b' hb'))
        (C (a t) * graphFirst t) z := by
  obtain ⟨c, hc, hcz⟩ := exists_scalar ha hz
  have hN : (pullHerm (isBlockMap_inr (ι := dualBlocks T)) (dualLine F.withStdMetric b hb)).h z =
      ‖c‖ * (pullHerm (isBlockMap_inl (ι₂ := dualBlocks T)) (dualLine F'.withStdMetric b' hb')).h z := by
    show (dualLine F.withStdMetric b hb).h (fun p => z (inrV p)) =
      ‖c‖ * (dualLine F'.withStdMetric b' hb').h (fun p => z (inlV p))
    have hfun : (fun p : Σ _ : Unit, T => z (inrV p)) =
        fun p => (fun _ : Unit => c) p.1 * ((fun q : Σ _ : Unit, T => (a q.2 : ℂ) * z (inlV q)) p) := by
      funext ⟨u, s⟩
      cases u
      exact hcz s
    rw [hfun, (dualLine F.withStdMetric b hb).smul _ _ (fun _ => hc), dualLine_h_stacked hb hb' hab]
    simp [dualLine]
  unfold logNorm
  rw [hN]
  simp only [graphSecond, graphFirst, map_X, map_mul, map_C, map_intCast, eval_X, eval_mul, eval_C, eq_intCast]
  rw [hcz t, norm_mul, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]
end GroundTheory.Heights₂.Heights.TopDualSimpleStacked
