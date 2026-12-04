-- Prove2me | solution 1 for GroundTheory.Global.classChar_toIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:34:10.256337+00:00
-- url     : https://prove2.me/submissions/31f5bfd5-f9aa-4e24-94c7-83f12f372807

import Mathlib
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_8b.hex_33.Def_GroundTheory_GlobalFields_TateThesis_RayClassDensity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open GroundTheory GroundTheory.Global
open IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable {G : Type*} [CommGroup G] [Finite G] (q : IdeleGroup K →* G)
  (hq : IsOpen (q.ker : Set (IdeleGroup K))) (hK : (IdeleGroup.diagonal K).range ≤ q.ker)
include hq hK
namespace GroundTheory.Global
theorem _root_.solution (φ : AddChar (Additive G) ℂ) (x : IdeleGroup K) :
    ((classChar q hq hK φ).toIdele x : ℂ) = φ (Additive.ofMul (q x)) :=
  rfl
end GroundTheory.Global
