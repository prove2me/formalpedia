-- Prove2me | solution 1 for NRR.TopBottomSeparator.bottom_mem_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:52:33.600251+00:00
-- url     : https://prove2.me/submissions/cf751721-dbaa-4691-a3ea-81b7702e7fe2

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic

set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]
namespace NRR.TopBottomSeparator
theorem _root_.solution
    (S : TopBottomSeparator X) (x : X) :
    (x, SignedInterval.left) ∈ S.lower :=
  S.bottom_subset_lower rfl
end NRR.TopBottomSeparator
