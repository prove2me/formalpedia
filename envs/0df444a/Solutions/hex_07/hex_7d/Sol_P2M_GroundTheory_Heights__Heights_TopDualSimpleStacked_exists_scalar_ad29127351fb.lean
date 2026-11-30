-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_exists_scalar_ad29127351fb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:52:09.222131+00:00
-- url     : https://prove2.me/submissions/67888167-ddc7-4f2a-84c4-9c2d88d8b0d9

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
import Theorems.hex_3a.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_TopDualSimpleStacked_minor_mem_2b64cbc16f0e
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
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
namespace GroundTheory.Heights₂.Heights.TopDualSimpleStacked
theorem _root_.solution {P : Ideal (MRing (dualBlocks T))} {a : T → ℤ} (ha : ∀ t, a t ≠ 0)
    {z : (Σ k, stackedBlocks T k) → ℂ} (hz : z ∈ mcPts (graphIdeal P (linForm (stackedDiag a)))) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s, z ⟨Sum.inr (), s⟩ = c * ((a s : ℂ) * z ⟨Sum.inl (), s⟩) := by
  have hmin : ∀ s t, z ⟨Sum.inr (), s⟩ * ((a t : ℂ) * z ⟨Sum.inl (), t⟩) =
      z ⟨Sum.inr (), t⟩ * ((a s : ℂ) * z ⟨Sum.inl (), s⟩) := by
    intro s t
    have h := hz.2 _ (minor_mem P a s t)
    simp only [graphFirst, graphSecond, map_sub, map_mul, map_X, map_C, map_intCast, eval_X, eval_C,
      eq_intCast] at h
    exact sub_eq_zero.mp h
  obtain ⟨t₁, ht₁⟩ := hz.1 (Sum.inl ())
  obtain ⟨t₂, ht₂⟩ := hz.1 (Sum.inr ())
  have hd : (a t₁ : ℂ) * z ⟨Sum.inl (), t₁⟩ ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr (ha t₁)) ht₁
  have hs : ∀ s, z ⟨Sum.inr (), s⟩ =
      z ⟨Sum.inr (), t₁⟩ / ((a t₁ : ℂ) * z ⟨Sum.inl (), t₁⟩) * ((a s : ℂ) * z ⟨Sum.inl (), s⟩) := by
    intro s
    rw [div_mul_eq_mul_div, eq_div_iff hd, hmin s t₁]
  refine ⟨_, fun h0 => ht₂ ?_, hs⟩
  rw [hs t₂, h0, zero_mul]
end GroundTheory.Heights₂.Heights.TopDualSimpleStacked
