-- Prove2me | solution 3 for LateralTheory.E.LeafLinePf.single_eqToHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:42.275575+00:00
-- url     : https://prove2.me/submissions/ab06eb28-7c9c-4a82-95ed-8e52f80c8a3f

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_3e.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_LeafLinePf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafLinePf
theorem solution {M : Type} [Monoid M] {x y : SingleObj M} (h : x = y) : (eqToHom h : x ⟶ y) = (1 : M) := by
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
