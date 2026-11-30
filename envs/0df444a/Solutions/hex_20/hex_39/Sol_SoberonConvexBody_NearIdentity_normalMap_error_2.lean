-- Prove2me | solution 2 for SoberonConvexBody.NearIdentity.normalMap_error
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:53:04.274166+00:00
-- url     : https://prove2.me/submissions/3148b2de-3889-45fb-b537-85dcad41b281

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Theorems.hex_8f.hex_27.Thm_SoberonConvexBody_NearIdentity_norm_four_le
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_92.hex_39.Thm_SoberonConvexBody_Tensors_IsONFrame_inner_toIsometry
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply



set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity
namespace SoberonConvexBody.NearIdentity
theorem _root_.solution {q : Fin 4 -> E4} (hq : IsONFrame q)
    (n : Fin 4 -> E4) (d : Real) (hd : 0 ≤ d)
    (h : forall i, norm (n i-q i) ≤ d) (x : E4) :
    norm (normalMap hq n x-x) ≤ 4*d*norm x := by
  have hcoord : forall i : Fin 4, |(normalMap hq n x-x) i| ≤ d*norm x := by
    intro i
    have heq : (normalMap hq n x-x) i = inner Real (hq.toIsometry x) (n i-q i) := by
      simp [inner_sub_right, IsONFrame.inner_toIsometry]
    rw [heq]
    calc
      |inner Real (hq.toIsometry x) (n i-q i)| ≤ norm (hq.toIsometry x)*norm (n i-q i) :=
        abs_real_inner_le_norm _ _
      _ = norm x * norm (n i-q i) := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ d*norm x := by
        have hm := mul_le_mul_of_nonneg_left (h i) (norm_nonneg x)
        nlinarith
  have hn := norm_four_le (normalMap hq n x-x) (d*norm x) (by positivity) hcoord
  nlinarith only [hn]
end SoberonConvexBody.NearIdentity
