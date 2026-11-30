-- Prove2me | solution 1 for GroundTheory.Automorphic.Adele2.measurePreserving_shear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:15:13.201335+00:00
-- url     : https://prove2.me/submissions/a3ffd71c-0d91-4ed1-b341-66950afa181d

import Mathlib
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing ENNReal
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace GroundTheory.Automorphic.Adele2
theorem _root_.solution (t : 𝔸[K]) :
    MeasurePreserving (fun p : 𝔸[K] × 𝔸[K] => (p.1, p.1 * t + p.2))
      ((adeleMeasure K).prod (adeleMeasure K)) ((adeleMeasure K).prod (adeleMeasure K)) := by
  have hc : Continuous fun p : 𝔸[K] × 𝔸[K] => p.1 * t + p.2 :=
    (continuous_fst.mul continuous_const).add continuous_snd
  exact MeasurePreserving.skew_product (μa := adeleMeasure K) (μb := adeleMeasure K)
    (μc := adeleMeasure K) (μd := adeleMeasure K) (f := id) (g := fun a b => a * t + b)
    (MeasurePreserving.id _) hc.measurable
    (Filter.Eventually.of_forall fun a => map_add_left_eq_self (adeleMeasure K) (a * t))
end GroundTheory.Automorphic.Adele2
