-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.JacobiTripleProductCore.extract_sign
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:45:52.505469+00:00
-- url     : https://prove2.me/submissions/f9c988c3-30ac-485f-a5b8-d01441cc461f

import Mathlib
import Definitions.hex_26.hex_84.Def_QEC_Coding_ExpanderCodes_JacobiTripleProductCore
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct QEC.Coding.TannerLiftedProduct.JacobiTripleProductCore
attribute [local instance] QEC.Coding.TannerLiftedProduct.JacobiTripleProductCore._p2m_local_instance_23589ab013_50
open PowerSeries
theorem solution (k ℓ : ℕ) :
    (-q ^ (2 * k + 1)) ^ ℓ = (-1) ^ ℓ * q ^ (ℓ * (2 * k + 1)) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
