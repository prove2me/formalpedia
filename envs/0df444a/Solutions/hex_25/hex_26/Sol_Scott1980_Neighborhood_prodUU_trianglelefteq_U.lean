-- Prove2me | solution 1 for Scott1980.Neighborhood.prodUU_trianglelefteq_U
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T23:39:11.35933+00:00
-- url     : https://prove2.me/submissions/71547f8a-0aad-4777-a600-9dcfd6dd8546

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

theorem solution : prod U U ⊴ U := by
  have h := (theorem_8_8_b_strong prodUUPresentation).choose_spec.choose_spec
  exact ⟨Dprime iTimes jTimes, Dprime_subsystem iTimes jTimes, ⟨dprimeEquiv iTimes jTimes h.1 h.2.1⟩⟩
