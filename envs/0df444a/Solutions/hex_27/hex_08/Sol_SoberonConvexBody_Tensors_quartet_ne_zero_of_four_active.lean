-- Prove2me | solution 1 for SoberonConvexBody.Tensors.quartet_ne_zero_of_four_active
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:57:46.606177+00:00
-- url     : https://prove2.me/submissions/0260d919-dba2-4b04-bce1-6cbfa932001a

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero


section
noncomputable section
namespace SoberonConvexBody.Tensors
private theorem divide_cubic_relation
    (a b c x y z : Real) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a * z + b * y + c * x = 0) :
    x / (a * b) + y / (a * c) + z / (b * c) = 0 := by
  have hp : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hm : (a * b * c) *
      (x / (a * b) + y / (a * c) + z / (b * c)) = 0 := by
    calc
      (a * b * c) * (x / (a * b) + y / (a * c) + z / (b * c))
          = a * z + b * y + c * x := by
            field_simp [ha, hb, hc] <;> ring
      _ = 0 := h
  exact (mul_eq_zero.mp hm).resolve_left hp
end SoberonConvexBody.Tensors
end
end

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution
    (a b c d m01 m02 m03 m12 m13 m23 : Real)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h012 : a * m12 + b * m02 + c * m01 = 0)
    (h013 : a * m13 + b * m03 + d * m01 = 0)
    (h023 : a * m23 + c * m03 + d * m02 = 0)
    (h123 : b * m23 + c * m13 + d * m12 = 0) :
    (m01 + a * b) * (m23 + c * d) +
      (m02 + a * c) * (m13 + b * d) +
      (m03 + a * d) * (m12 + b * c) ≠ 0 := by
  let r01 := m01 / (a * b)
  let r02 := m02 / (a * c)
  let r03 := m03 / (a * d)
  let r12 := m12 / (b * c)
  let r13 := m13 / (b * d)
  let r23 := m23 / (c * d)
  have e012 : r01 + r02 + r12 = 0 :=
    divide_cubic_relation a b c m01 m02 m12 ha hb hc h012
  have e013 : r01 + r03 + r13 = 0 :=
    divide_cubic_relation a b d m01 m03 m13 ha hb hd h013
  have e023 : r02 + r03 + r23 = 0 :=
    divide_cubic_relation a c d m02 m03 m23 ha hc hd h023
  have e123 : r12 + r13 + r23 = 0 :=
    divide_cubic_relation b c d m12 m13 m23 hb hc hd h123
  have er23 : r23 = r01 := by linarith
  have er13 : r13 = r02 := by linarith
  have er12 : r12 = r03 := by linarith
  have esum : r01 + r02 + r03 = 0 := by linarith
  have hfactor :
      (m01 + a * b) * (m23 + c * d) +
        (m02 + a * c) * (m13 + b * d) +
        (m03 + a * d) * (m12 + b * c) =
      (a * b * c * d) *
        ((r01 + 1) * (r23 + 1) + (r02 + 1) * (r13 + 1) +
          (r03 + 1) * (r12 + 1)) := by
    dsimp [r01, r02, r03, r12, r13, r23]
    field_simp [ha, hb, hc, hd] <;> ring
  have hpositive : 0 <
      (r01 + 1) * (r23 + 1) + (r02 + 1) * (r13 + 1) +
        (r03 + 1) * (r12 + 1) := by
    rw [er23, er13, er12]
    nlinarith [sq_nonneg r01, sq_nonneg r02, sq_nonneg r03]
  rw [hfactor]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd)
    (ne_of_gt hpositive)
end SoberonConvexBody.Tensors
