-- Prove2me | solution 1 for GroundTheory.Global.integrableOn_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:43:31.837709+00:00
-- url     : https://prove2.me/submissions/35f5b053-00a4-4551-8bc7-165d0df405aa

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution (χ : HeckeCharacter K) :
    IntegrableOn (fun u : normOneSubgroup K ↦ (χ.toIdele (u : IdeleGroup K) : ℂ))
      (normOneFundamentalDomain K) (normOneMeasure K) :=
  ((continuous_subtype_val.comp (χ.continuous_toIdele.comp
    continuous_subtype_val)).continuousOn.integrableOn_compact
    (isCompact_closure_normOneFundamentalDomain K)).mono_set subset_closure
end GroundTheory.Global
