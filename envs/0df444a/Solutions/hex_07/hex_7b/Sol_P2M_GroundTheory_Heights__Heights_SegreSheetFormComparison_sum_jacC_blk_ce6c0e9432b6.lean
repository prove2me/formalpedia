-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_sum_jacC_blk_ce6c0e9432b6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:58:36.550135+00:00
-- url     : https://prove2.me/submissions/305839e6-e9be-4c42-9bf6-cc020a76f7ab

import Mathlib
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
import Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix Filter Topology ReciprocityTheory.AnForm
open ReciprocityTheory.AnForm.A (jacC)
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm pot segre)
open scoped ContDiff ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.SegreSheetFormComparison
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (jj : (k : K) → ι k)
omit [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.SegreSheetFormComparison
theorem _root_.solution (t : Fin (NN ι) → ℂ) :
    ∑ k, (jacC (⇑(blk ι k)) t)ᵀ * (jacC (⇑(blk ι k)) t).map (starRingEnd ℂ) = 1 := by
  classical
  have hj : ∀ k, jacC (⇑(blk ι k)) t =
      Matrix.of fun r b => (Pi.single b (1 : ℂ) : Fin (NN ι) → ℂ) (eS ι ⟨k, r⟩) := by
    intro k
    ext r b
    simp only [jacC, Matrix.of_apply, ContinuousLinearMap.fderiv]
    rfl
  ext b c
  simp only [hj, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.of_apply]
  rw [← Fintype.sum_sigma (fun q : Σ k, Fin (nk ι k) => (Pi.single b (1 : ℂ) : Fin (NN ι) → ℂ) (eS ι q) *
    (starRingEnd ℂ) ((Pi.single c (1 : ℂ) : Fin (NN ι) → ℂ) (eS ι q))),
    Equiv.sum_comp (eS ι) (fun a => (Pi.single b (1 : ℂ) : Fin (NN ι) → ℂ) a *
      (starRingEnd ℂ) ((Pi.single c (1 : ℂ) : Fin (NN ι) → ℂ) a))]
  simp [Pi.single_apply, Matrix.one_apply, eq_comm]
end GroundTheory.Heights₂.Heights.SegreSheetFormComparison
