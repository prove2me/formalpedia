-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.JacobiTripleProductCore.constantCoeff_q_mul_aI
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:48.487807+00:00
-- url     : https://prove2.me/submissions/124ad343-1b5e-4f64-a892-e298579c11a8

import Mathlib
import Definitions.hex_26.hex_84.Def_QEC_Coding_ExpanderCodes_JacobiTripleProductCore
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct QEC.Coding.TannerLiftedProduct.JacobiTripleProductCore
attribute [local instance] QEC.Coding.TannerLiftedProduct.JacobiTripleProductCore._p2m_local_instance_23589ab013_50
open PowerSeries
theorem solution : (q * aI : R).constantCoeff = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
