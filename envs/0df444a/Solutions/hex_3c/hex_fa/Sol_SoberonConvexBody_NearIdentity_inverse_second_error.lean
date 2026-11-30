-- Prove2me | solution 1 for SoberonConvexBody.NearIdentity.inverse_second_error
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:12:58.217169+00:00
-- url     : https://prove2.me/submissions/a03a88d6-0698-4bf2-98bb-5a54fa09a735

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Theorems.hex_87.hex_d8.Thm_SoberonConvexBody_NearIdentity_inverse_error

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity
namespace SoberonConvexBody.NearIdentity
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) (k : Real) (hk0 : 0 ≤ k)
    (hk : k ≤ 1/2) (he : forall x, norm (e x-x) ≤ k*norm x) (x : E4) :
    norm (e.symm x-x+(e x-x)) ≤ 2*k^2*norm x := by
  have hid : e.symm x-x+(e x-x) = e (x-e.symm x)-(x-e.symm x) := by
    rw [map_sub, e.apply_symm_apply]
    abel
  rw [hid]
  have h := he (x-e.symm x)
  have hi := inverse_error e k hk0 hk he x
  rw [norm_sub_rev] at hi
  have hm := mul_le_mul_of_nonneg_left hi hk0
  nlinarith
end SoberonConvexBody.NearIdentity
