-- Prove2me | solution 3 for LateralTheory.KummerTheory.ExactPf.mzero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:09:27.550394+00:00
-- url     : https://prove2.me/submissions/6609a63a-e65c-4f07-8f21-7c79d7f7e186

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_31.hex_e6.Def_Development_EtaleCohomology_KummerTheory_ExactPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ExactPf
open LateralTheory.KummerTheory LateralTheory.KummerTheory.ContCut
variable {R : Type} [CommRing R]
theorem solution {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} : Sec.map φ (0 : Sec F U) = 0 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Sec; first | rfl | ring | abel | norm_num | simp_all | grind)
