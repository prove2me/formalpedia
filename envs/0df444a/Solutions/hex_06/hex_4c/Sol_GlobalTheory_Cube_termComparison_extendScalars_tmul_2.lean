-- Prove2me | solution 2 for GlobalTheory.Cube.termComparison_extendScalars_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:30:12.887092+00:00
-- url     : https://prove2.me/submissions/10fd919f-c2d9-4883-800e-b4ccf4bd592f

import Mathlib
import Definitions.hex_59.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsIsoTermComparisonRestrictScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
universe v v' u u'
open GlobalTheory
open TensorProduct
variable {ι : Type} {R : Type u} [CommRing R]
open ChangeOfRings
theorem solution {S : Type u'} [CommRing S] (f : R →+* S)
    (A : Cube.{v} ι R) (p : ℕ) (c : S) (x : Cube.Term A p) (s : {s : Finset ι // s.card = p}) :
    (Cube.termComparison (ModuleCat.extendScalars f) A p).hom (c ⊗ₜ[R,f] x) s =
      c ⊗ₜ[R,f] x s := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
