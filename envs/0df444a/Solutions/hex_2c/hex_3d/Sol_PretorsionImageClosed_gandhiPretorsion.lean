-- Prove2me | solution 1 for PretorsionImageClosed.gandhiPretorsion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T09:28:29.765797+00:00
-- url     : https://prove2.me/submissions/7cfae6a6-9fcc-45dc-b646-6309ad9d6eae

module
public import Definitions.hex_a2.hex_04.Def_PretorsionImageClosed_Realizations_TheoremA
public import Definitions.hex_52.hex_f8.Def_PretorsionImageClosed_Pretorsion_Lattice
public import Definitions.hex_18.hex_5b.Def_PretorsionImageClosed_Length_Modules
public import Definitions.hex_72.hex_f0.Def_PretorsionImageClosed_LinearQuiver_CutoffRestriction
public import Definitions.hex_e2.hex_e7.Def_PretorsionImageClosed_LinearQuiver_FamilyRestriction
public import Definitions.hex_a2.hex_62.Def_PretorsionImageClosed_MainTheorems
public import Theorems.hex_d5.hex_4a.Thm_PretorsionImageClosed_LinearQuiver_cpSum_eq
public import Theorems.hex_fc.hex_a8.Thm_PretorsionImageClosed_LinearQuiver_finsum_pretorsionWeight
public import Theorems.hex_0c.hex_e0.Thm_PretorsionImageClosed_Statement_isGandhiFirst_gandhiFirst


set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits Statement
universe u
namespace PretorsionImageClosed
theorem _root_.solution : Statement.GandhiPretorsion.{u} := by
  refine ⟨⟨gandhiFirst, isGandhiFirst_gandhiFirst⟩, ?_⟩
  intro k _ n
  refine ⟨inferInstance, fun B hB => ?_⟩
  rw [LinearQuiver.finsum_pretorsionWeight]
  exact LinearQuiver.cpSum_eq hB n
end PretorsionImageClosed
