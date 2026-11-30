-- Prove2me | solution 1 for NRR.NiceMV.isClosed_zeroFiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:54:54.830293+00:00
-- url     : https://prove2.me/submissions/658862f7-cbeb-4933-acda-ab378e84101a

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
import Theorems.hex_67.hex_49.Thm_NRR_NiceMV_continuous_eval_fiber

set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
namespace NRR.NiceMV
theorem _root_.solution
    (φ : NiceMV X) (x : X) :
    IsClosed (φ.zeroFiber x) :=
  isClosed_eq (φ.continuous_eval_fiber x) continuous_const
end NRR.NiceMV
