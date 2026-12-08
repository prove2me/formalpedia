-- Prove2me | solution 3 for GroundTheory.ProfCoh.piProj_f_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:36:20.417152+00:00
-- url     : https://prove2.me/submissions/5374b146-91b5-437a-9e73-54d8f57d70da

import Mathlib
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomologyMapPiLiftPiHomologyIsoHom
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
variable {ι : Type u} (K : ι → CochainComplex (ModuleCat.{u} k) ℕ)
theorem solution (v : ι) (n : ℕ) (x : (piComplex K).X n) :
    ((piProj K v).f n).hom x = x v := by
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
  | (try unfold piProj; first | rfl | simp_all | ring | omega | grind | aesop)
