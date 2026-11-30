-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_ptNormSq_sec_e54d18b3a53d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:55:44.578011+00:00
-- url     : https://prove2.me/submissions/39d6f4d4-09bc-4878-a5e1-c2d95a06dc19

import Mathlib
import Definitions.hex_31.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionPullback
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_b6.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionPullback
import Theorems.hex_17.hex_23.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_normRatio_torus_1c8ce3fa9ea4
import Theorems.hex_a6.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_sec_apply_of_mem_34952c3e1bc4
import Theorems.hex_22.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_exp_weight_987ffe8b10c3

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter
  Topology Set
open scoped ContDiff ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionPullback
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMBlockDatum D K ι Ω)
variable {m : ℕ} (pt : Fin m → d.R.X) (hcov : ∀ x, ∃ i, x ∈ nbhd d (pt i))
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionPullback
theorem _root_.solution {n : ℕ} {f : MRing ι} (hf : IsMultiHomog f (blockDeg d.k₀ n)) (x : d.R.X) :
    ptNormSq (weight d pt hcov) n (sec d pt hcov f) x =
      (‖eval (blockPt d x) (map (Int.castRingHom ℂ) f)‖ / d.A.h (blockPt d x) ^ n) ^ 2 := by
  unfold ptNormSq
  set i := chartIdx (atlas d pt hcov) x
  have hx : x ∈ ((atlas d pt hcov).chart i).source := Classical.choose_spec ((atlas d pt hcov).cover x)
  have horb : SameOrbit (d.R.lift (pt i) x) (blockPt d x) :=
    d.R.compat _ _ x ⟨mem_atlas_source d pt hcov hx, d.R.mem_U x⟩
  rw [← normRatio_torus hf d.A d.deg horb]
  have hpos : 0 < d.A.h (d.R.lift (pt i) x) := d.A.pos _ (lift_mem d pt hcov hx).1
  rw [sec_apply_of_mem d pt hcov f hx]
  show ‖_‖ ^ 2 * Real.exp (-(n : ℝ) * (2 * Real.log (d.A.h (d.R.lift (pt i) x)))) = _
  rw [exp_weight hpos, div_pow]
  field_simp
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionPullback
