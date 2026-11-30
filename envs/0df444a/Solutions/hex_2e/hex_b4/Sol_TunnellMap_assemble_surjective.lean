-- Prove2me | solution 1 for TunnellMap.assemble_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:57:24.148801+00:00
-- url     : https://prove2.me/submissions/c4b7d4bc-bd20-4f2e-b325-21da0765444f

import Definitions.hex_76.hex_4e.Def_TunnellMap_Basic
import Definitions.hex_09.hex_ca.Def_TunnellMap_Assembly
import Theorems.hex_77.hex_cc.Thm_TunnellMap_assemble_inl
import Theorems.hex_64.hex_e0.Thm_TunnellMap_assemble_inr
import Theorems.hex_9a.hex_89.Thm_TunnellMap_evenEquiv_apply
import Theorems.hex_ba.hex_cc.Thm_TunnellMap_evenEquiv_symm_apply
attribute [local simp] TunnellMap.evenEquiv_apply
attribute [local simp] TunnellMap.evenEquiv_symm_apply


attribute [local simp] TunnellMap.assemble_inl
attribute [local simp] TunnellMap.assemble_inr

set_option autoImplicit true
open TunnellMap
variable {E O A : Type*}
namespace TunnellMap
theorem _root_.solution (even : E ≃ A) (odd : O ≃ A) :
    Function.Surjective (assemble even odd) := by
  intro a
  exact ⟨Sum.inl (even.symm a), by simp⟩
end TunnellMap
