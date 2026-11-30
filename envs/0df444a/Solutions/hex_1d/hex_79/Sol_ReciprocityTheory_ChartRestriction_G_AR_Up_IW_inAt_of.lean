-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.IW.inAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:50:00.697323+00:00
-- url     : https://prove2.me/submissions/45881865-081a-4fe7-b05c-c939e69ad232

import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Definitions.hex_d8.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfN
import Theorems.hex_f9.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_muF_lintegral
import Theorems.hex_e7.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_rhoF_split
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_38.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_densF_pos
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.IW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Metric
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.IW
theorem _root_.solution (x0 : Frame X.Ψ r) (Fp : Wt X.Ψ r) (ψ : Frame X.Ψ r → ℝ) (bb : ℝ) (F : V (nd X) → ℂ)
    (hint : ∫⁻ z in OmF X x0, ENNReal.ofReal (‖F z‖ ^ 2 * rhoF X x0 Fp ψ bb z) < ⊤) :
    InAt X x0 (Wpsi X Fp ψ) bb F := by
  have hmeas : MeasurableSet (OmF X x0) := (ExF.isOpen_OmF X x0).measurableSet
  unfold InAt
  rw [muF_lintegral]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hint
  filter_upwards [ae_restrict_mem hmeas] with z hz
  have hd := (densF_pos X x0 hz).le
  have hz' : cpt X x0 z ∈ X.dom := hz
  have hW : Wpsi X Fp ψ (cpt X x0 z) =
      ENNReal.ofReal (Real.exp (-(phla X Fp (cpt X x0 z) + ψ (cpt X x0 z)))) := by
    unfold Wpsi; rw [if_pos hz']
  have hk : 0 < kaF X x0 bb z := Real.exp_pos _
  rw [hW, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hd,
    rhoF_split X x0 Fp ψ bb hz]
  apply le_of_eq
  congr 1
  ring
end ReciprocityTheory.ChartRestriction.G.AR.Up.IW
