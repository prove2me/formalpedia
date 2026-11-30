-- Prove2me | solution 1 for GlobalTheory.IwConst.Shear.vol_shear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:06:07.07487+00:00
-- url     : https://prove2.me/submissions/c0a2bf8d-b6c2-41db-bf61-4c78febae39a

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_2d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeShearedBalls
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
noncomputable section
open GlobalTheory GlobalTheory.IwConst GlobalTheory.IwConst.Shear
namespace GlobalTheory.IwConst.Shear
theorem _root_.solution {G Z : Type} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSpace Z]
    (μ : Measure G) [μ.IsAddRightInvariant] [SFinite μ] (ν : Measure Z) [SFinite ν] (f : Z → G)
    (hf : Measurable f) (s : Set (G × Z)) (hs : MeasurableSet s) :
    (μ.prod ν) {p | (p.1 + f p.2, p.2) ∈ s} = (μ.prod ν) s := by
  have hm : MeasurableSet {p : G × Z | (p.1 + f p.2, p.2) ∈ s} :=
    (show Measurable fun p : G × Z => (p.1 + f p.2, p.2) by fun_prop) hs
  rw [Measure.prod_apply_symm hm, Measure.prod_apply_symm hs]
  refine lintegral_congr fun z => ?_
  exact measure_preimage_add_right μ (f z) ((fun x => (x, z)) ⁻¹' s)
end GlobalTheory.IwConst.Shear
