-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeDimensionOne_proof_b5a6fd5cab3e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:14.182131+00:00
-- url     : https://prove2.me/submissions/6028e078-d258-4d0b-a051-b8b412515819

import Mathlib
import Definitions.hex_cc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BirationalYPt
import Definitions.hex_0a.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsFurther
import Definitions.hex_9b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConstantShift
import Definitions.hex_dd.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelConstShift
import Definitions.hex_82.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_Imports
import Theorems.hex_5f.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ConstantShift_proof_a5e476ddade5
import Theorems.hex_b9.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G4_proof_45e4e3e1c269
import Theorems.hex_71.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_constShift_a_75f3ec3e20fc
import Theorems.hex_ff.hex_50.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_constShift_h_0be041660da2
import Theorems.hex_22.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_small_section_of_arithmeticVolume_pos_a28266d928c1
import Theorems.hex_41.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isConjInvariantH_constShift_71247cd1805f
import Theorems.hex_4f.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isSemipositiveRel_constShift_f204e1894323


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ArithmeticVolumeDimensionOne
theorem _root_.solution (hG6 : ArithmeticVolumeBigDimensionOne.Statement) : ArithmeticVolumeDimensionOne.Statement := by
  intro K _ ι _ Ω _ _ y M P0 II hII har hb hM hpos
  set T := II K ι (mCoordIdeal y) 1 (fun _ => M)
  set g := geomDeg (mCoordIdeal y) M 0
  have hden : 0 < 2 * (|g| + 1) := by positivity
  set η := T / (2 * (|g| + 1))
  have hη0 : 0 < η := div_pos hpos hden
  have he : η * (2 * (|g| + 1)) = T := div_mul_cancel₀ T hden.ne'
  have hηlt : η * g < T := by
    have h1 : η * g ≤ η * |g| := mul_le_mul_of_nonneg_left (le_abs_self g) hη0.le
    nlinarith
  have hshift := ConstantShift.proof K ι (II K ι) (mCoordIdeal y) 0 M η (hII K ι) har hM.semipos.1
  have hpos' : 0 < II K ι (mCoordIdeal y) 1 (fun _ => HermLine.constShift M η) := by
    have e : II K ι (mCoordIdeal y) 1 (fun _ => HermLine.constShift M η) = T - ((0 : ℕ) + 1 : ℝ) * η * g :=
      hshift
    rw [e]
    push_cast
    linarith
  have hvol := hG6 K ι Ω y (HermLine.constShift M η) P0 II hII har hb hM.normalForm_baseLattice_le_dualSpan_sup_line
    (isSemipositiveRel_constShift hM.semipos η) (by rw [constShift_a]; exact hM.nef)
    (isConjInvariantH_constShift hM.conjInv η)
  obtain ⟨n, hn, s, hs, hs0, hsmall⟩ := exists_small_section_of_arithmeticVolume_pos (hpos'.trans_le hvol)
  have hn' : (0 : ℝ) < n * η := mul_pos (by exact_mod_cast hn) hη0
  refine ⟨n, s, hn, by rwa [constShift_a] at hs, hs0, Real.exp (-(n * η)), ?_, ?_⟩
  · rw [Real.exp_lt_one_iff]
    linarith
  · intro dg dh g' h z hg hh hdeg heq hz
    have hle := hsmall dg dh g' h z hg hh (by rw [constShift_a]; exact hdeg) heq hz
    have e : Real.exp (-(n * η)) = Real.exp (-η) ^ n := by
      rw [← Real.exp_nat_mul]
      ring_nf
    refine hle.trans (le_of_eq ?_)
    rw [constShift_h, mul_pow, e]
    ring
end ArithmeticVolumeDimensionOne
end GroundTheory.Heights₂.Heights.HilbertSamuel
