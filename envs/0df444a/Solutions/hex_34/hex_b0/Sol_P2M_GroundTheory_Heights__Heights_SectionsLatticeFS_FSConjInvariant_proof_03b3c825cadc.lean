-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_FSConjInvariant_proof_03b3c825cadc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T02:34:33.750169+00:00
-- url     : https://prove2.me/submissions/70245a05-5f55-4c82-a705-7e245507a733

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_fe.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSConjInvariant
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_ad.hex_58.Thm_P2M_GroundTheory_Heights__Heights_CP_conjVec_apply_9c3c87898f6f
import Theorems.hex_11.hex_70.Thm_P2M_GroundTheory_Heights__Heights_CP_conj_mk_28057e60e1b0
import Theorems.hex_10.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_CP_continuous_conj_d9f653ebea3f
import Theorems.hex_9e.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_eq_c18037e5db90
import Theorems.hex_7b.hex_91.Thm_P2M_GroundTheory_Heights__Heights_CP_measurable_fsVolumeDensity_3dd24d3b5616
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS
namespace FSConjInvariant
theorem _root_.solution : FSConjInvariant.Statement := by
  intro N
  let cv : (Fin N → ℂ) → (Fin N → ℂ) := fun z k => starRingEnd ℂ (z k)
  have hc : MeasurePreserving (starRingEnd ℂ) (volume : Measure ℂ) volume :=
    LinearIsometryEquiv.measurePreserving Complex.conjLIE
  have hcv : MeasurePreserving cv volume volume := volume_preserving_pi fun _ => hc
  have hchart : CP.conj ∘ CP.chartInv 0 = CP.chartInv 0 ∘ cv := by
    funext z
    simp only [Function.comp, CP.chartInv, CP.conj_mk]
    congr 1
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [CP.conjVec_apply]
    · have h1 := CP.chartVec_succAbove (0 : Fin (N + 1)) z j
      have h2 := CP.chartVec_succAbove (0 : Fin (N + 1)) (cv z) j
      simp only [Fin.succAbove_zero] at h1 h2
      rw [CP.conjVec_apply, h1, h2]
  have hdens : ∀ z, CP.fsVolumeDensity (0 : Fin (N + 1)) (cv z) = CP.fsVolumeDensity 0 z := by
    intro z
    simp only [CP.fsVolumeDensity_eq, normSqSum, cv, Complex.norm_conj]
  have hmeas : Measurable fun z => ENNReal.ofReal (CP.fsVolumeDensity (0 : Fin (N + 1)) z) :=
    ENNReal.measurable_ofReal.comp (CP.measurable_fsVolumeDensity 0)
  have hmap : (CP.fsChartMeasure (N := N) 0).map cv = CP.fsChartMeasure 0 := by
    ext s hs
    rw [Measure.map_apply hcv.measurable hs, CP.fsChartMeasure,
      withDensity_apply _ (hcv.measurable hs), withDensity_apply _ hs,
      ← hcv.setLIntegral_comp_preimage hs hmeas]
    simp only [hdens]
  rw [CP.fsMeasure, Measure.map_map CP.continuous_conj.measurable (CP.measurable_chartInv 0), hchart,
    ← Measure.map_map (CP.measurable_chartInv 0) hcv.measurable, hmap]
end FSConjInvariant
end GroundTheory.Heights₂.Heights.SectionsLatticeFS
