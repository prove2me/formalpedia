-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalProjection.evAt_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:57:31.088901+00:00
-- url     : https://prove2.me/submissions/a8281ee3-7d00-48b5-9770-0518c6c4b0c3

import Mathlib
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_8c.hex_93.Def_GroundTheory_AutomorphicForms_CuspidalProjection_ContinuousFiniteAdeleSingleAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalProjection
open Reduction AutomorphicForm CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n r : ℕ} (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Automorphic.CuspidalProjection
theorem _root_.solution (x : 𝔸[K]) : evAt v x = x.2 v := rfl
end GroundTheory.Automorphic.CuspidalProjection
