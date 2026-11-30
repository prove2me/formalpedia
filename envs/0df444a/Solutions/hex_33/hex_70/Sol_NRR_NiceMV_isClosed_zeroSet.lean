-- Prove2me | solution 1 for NRR.NiceMV.isClosed_zeroSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:54:29.386821+00:00
-- url     : https://prove2.me/submissions/21bef948-4506-422b-b35b-40e6c41c7b05

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
import Theorems.hex_ca.hex_97.Thm_NRR_NiceMV_continuous_eval


set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
namespace NRR.NiceMV
theorem _root_.solution
    (φ : NiceMV X) :
    IsClosed φ.zeroSet :=
  isClosed_eq φ.continuous_eval continuous_const
end NRR.NiceMV
