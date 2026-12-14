-- Prove2me | solution 2 for FunctorialResolution.EmbeddedResolution.unitMultiIndex_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:25:09.78473+00:00
-- url     : https://prove2.me/submissions/a765d5c0-c8f5-4f93-984d-8bea1bb6fcb7

import Mathlib
import Definitions.hex_e4.hex_c7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_MultiIndexDerivation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
theorem solution {h : ℕ} (i j : Fin h) :
    unitMultiIndex i j = if j = i then 1 else 0 := by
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
  | (try unfold unitMultiIndex; first | rfl | simp_all | ring | omega | grind | aesop)
