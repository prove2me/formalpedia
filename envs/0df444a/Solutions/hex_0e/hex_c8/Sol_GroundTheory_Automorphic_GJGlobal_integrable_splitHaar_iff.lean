-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.integrable_splitHaar_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:24:05.547901+00:00
-- url     : https://prove2.me/submissions/5561fb1c-779c-48f6-9a05-04537df3338b

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set
open scoped NumberField.AdeleRing ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction RightCosetSpace GroundTheory.Global
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (hn : 0 < n) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] (H : AdelicGLn.AdelicGL K n → E) :
    Integrable H (splitHaar hn μ) ↔
      Integrable (fun p : normOneGL K n × {r : ℝ // 0 < r} =>
        H ((p.1 : AdelicGLn.AdelicGL K n) * centralSection K n p.2)) (μ.prod posRealMeasure) :=
  integrable_map_equiv (splitEquiv (K := K) hn) H
end GroundTheory.Automorphic.GJGlobal
