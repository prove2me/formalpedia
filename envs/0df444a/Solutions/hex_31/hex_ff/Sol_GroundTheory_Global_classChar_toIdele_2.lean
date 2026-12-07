-- Prove2me | solution 2 for GroundTheory.Global.classChar_toIdele
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:43:56.295716+00:00
-- url     : https://prove2.me/submissions/50c95fb8-87f8-4291-9467-075a10bd6fbe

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
theorem solution (φ : AddChar (Additive G) ℂ) (x : IdeleGroup K) :
    ((classChar q hq hK φ).toIdele x : ℂ) = φ (Additive.ofMul (q x)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
