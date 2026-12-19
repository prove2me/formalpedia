-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardLCuspidal.localComp_Ev_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:35:38.130456+00:00
-- url     : https://prove2.me/submissions/34bd7aee-3edd-49e8-9c2c-01be9d3c6b82

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
import Theorems.hex_82.hex_17.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_fre_ne
import Theorems.hex_ef.hex_3d.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_finComp_finEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm AdelicGLn GLnLocal
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardLCuspidal
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (x : GL (Fin n) (v.adicCompletion K))
    {w : HeightOneSpectrum (𝓞 K)} (hw : w ≠ v) :
    GJStandardL.localComp n w (Ev v x) = 1 := by
  show finiteRestrictedEquiv K n (GJStandardL.finComp K n (finEmb K n (localEmbedding v x))) w = 1
  rw [finComp_finEmb, fre_ne v x hw]
end GroundTheory.Automorphic.GJStandardLCuspidal
