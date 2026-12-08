-- Prove2me | solution 3 for GroundTheory.Global.coe_circleChar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:39:39.120485+00:00
-- url     : https://prove2.me/submissions/1f82e2f7-1b20-4d8f-bfac-050429b42e39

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
variable {A : Type*} [AddCommGroup A] [Finite A]
variable {G : Type*} [CommGroup G] [Finite G]
theorem solution (φ : AddChar (Additive G) ℂ) (g : G) :
    (circleChar φ g : ℂ) = φ (Additive.ofMul g) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Additive.ofMul; first | rfl | simp_all | ring | omega | grind | aesop)
