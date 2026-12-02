-- Prove2me | solution 1 for InteractionElim.Main.eq_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:00:16.615209+00:00
-- url     : https://prove2.me/submissions/390c2aff-fb86-409f-9b94-ffa72ee64792

import Definitions.hex_ca.hex_14.Def_InteractionElim_Main_Protocol
set_option autoImplicit false

open InteractionElim.Main

theorem solution (I : Instance) : Cad I ≤ Cpre I ∧ Cpre I ≤ Clin I := by
  unfold Cad Cpre Clin
  constructor
  · refine le_iInf fun pr => le_iInf fun h => ?_
    exact iInf_le_of_le pr (iInf_le_of_le ⟨h.1, h.2.1⟩ le_rfl)
  · refine le_iInf fun pr => le_iInf fun h => ?_
    exact iInf_le_of_le pr (iInf_le_of_le ⟨h.1, h.2.1, h.2.2.1⟩ le_rfl)
