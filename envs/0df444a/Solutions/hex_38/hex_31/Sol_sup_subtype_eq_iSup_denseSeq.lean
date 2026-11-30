-- Prove2me | solution 1 for sup_subtype_eq_iSup_denseSeq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:12:15.435113+00:00
-- url     : https://prove2.me/submissions/cc9d72f8-b281-4304-b0bb-92e4400c1d97

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_6b.hex_52.Def_SLT_SeparableSpaceSup
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Theorems.hex_4c.hex_15.Thm_separableSpaceSup_eq_real


set_option autoImplicit false
open Set Metric Real MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators ENNReal
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω]
variable {A : Type v} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} (hs : TotallyBounded s) (hsne : s.Nonempty)
    {f : A → ℝ} (hcont : Continuous (fun (t : ↥s) => f t.1)) :
    ⨆ (t : ↥s), f t.1 = ⨆ n : ℕ, f (denseSeqInTB hs hsne n).1 := by
  letI : Nonempty (↥s) := hsne.to_subtype
  letI : SeparableSpace (↥s) := hs.isSeparable.separableSpace
  unfold denseSeqInTB
  exact separableSpaceSup_eq_real hcont
