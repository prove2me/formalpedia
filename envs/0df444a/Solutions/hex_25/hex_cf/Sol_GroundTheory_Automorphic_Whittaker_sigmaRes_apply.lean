-- Prove2me | solution 1 for GroundTheory.Automorphic.Whittaker.sigmaRes_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:36:24.259103+00:00
-- url     : https://prove2.me/submissions/3e2ca9ec-fee7-4ce7-980c-7e251d60b62e

import Mathlib
import Definitions.hex_61.hex_2c.Def_GroundTheory_AutomorphicForms_WhittakerLocal
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_85.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatDual
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_d5.hex_8b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicGroups

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Topology Filter Set
open scoped RestrictedProduct
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Whittaker
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable (n : ℕ)
namespace GroundTheory.Automorphic.Whittaker
theorem _root_.solution (x : FinRes K n) (v : HeightOneSpectrum (𝓞 K)) :
    sigmaRes K n x v = sigma (x v) := rfl
end GroundTheory.Automorphic.Whittaker
