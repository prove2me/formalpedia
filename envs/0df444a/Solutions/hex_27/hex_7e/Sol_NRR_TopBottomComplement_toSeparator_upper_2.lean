-- Prove2me | solution 2 for NRR.TopBottomComplement.toSeparator_upper
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:56.009174+00:00
-- url     : https://prove2.me/submissions/4b7f6353-adc6-4f16-8cbb-d18f6acab201

import Mathlib
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
set_option autoImplicit true
open NRR
open NRR.TopBottomComplement
variable {X : Type*} [TopologicalSpace X]
variable {carrier : Set (X × SignedInterval)}
theorem solution
    (D : TopBottomComplement X carrier)
    (hcarrier : IsClosed carrier) :
    (D.toSeparator hcarrier).upper = D.upper := by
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
  | (try unfold D.toSeparator; try unfold upper; try unfold D.upper; first | rfl | ring | abel | norm_num | simp_all | grind)
