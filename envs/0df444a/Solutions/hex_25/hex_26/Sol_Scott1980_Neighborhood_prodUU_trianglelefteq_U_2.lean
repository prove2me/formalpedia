-- Prove2me | solution 2 for Scott1980.Neighborhood.prodUU_trianglelefteq_U
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:04:59.255487+00:00
-- url     : https://prove2.me/submissions/00245a14-cd27-4de2-986f-27f38dccfb71

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
import Theorems.hex_52.hex_2c.Thm_Scott1980_Neighborhood_iTimes_comp_jTimes_le
import Theorems.hex_38.hex_fa.Thm_Scott1980_Neighborhood_jTimes_comp_iTimes
import Theorems.hex_4d.hex_5d.Thm_Scott1980_Neighborhood_trianglelefteq_of_projectionPair


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
namespace Scott1980.Neighborhood
theorem _root_.solution : prod U U ⊴ U :=
  trianglelefteq_of_projectionPair iTimes jTimes jTimes_comp_iTimes iTimes_comp_jTimes_le
end Scott1980.Neighborhood
