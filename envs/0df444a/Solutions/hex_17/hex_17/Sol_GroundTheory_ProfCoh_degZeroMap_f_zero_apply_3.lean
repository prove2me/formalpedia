-- Prove2me | solution 3 for GroundTheory.ProfCoh.degZeroMap_f_zero_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:32.371128+00:00
-- url     : https://prove2.me/submissions/37a85cd8-99f4-4266-8d4b-c370c396f546

import Mathlib
import Definitions.hex_ff.hex_c4.Def_GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
import Definitions.hex_9d.hex_be.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
theorem solution {E E' : ModuleCat.{u} k} (f : E ⟶ E') (e : (degZeroComplex E).X 0) :
    ((degZeroMap f).f 0).hom e = f.hom e := by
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
  | (try unfold degZeroMap; try unfold f.hom; first | rfl | simp_all | ring | omega | grind | aesop)
