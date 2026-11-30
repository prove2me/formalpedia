-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise724.deMorganT_isComputable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:07:55.561462+00:00
-- url     : https://prove2.me/submissions/c1ec85f0-33e0-4eb2-a8a6-8311e4b91938

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
import Theorems.hex_9a.hex_8e.Thm_Scott1980_Neighborhood_Exercise724_notT_lifted_isComputable
import Theorems.hex_f3.hex_f5.Thm_Scott1980_Neighborhood_Exercise724_andT_lifted_isComputable
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_97.hex_65.Thm_P2M_Scott1980_Neighborhood_proj__isComputable_ddaaf9f62698
import Theorems.hex_f2.hex_ea.Thm_P2M_Scott1980_Neighborhood_proj__isComputable_fdd94376844f
import Theorems.hex_ae.hex_06.Thm_Scott1980_Neighborhood_comp_isComputable
import Theorems.hex_29.hex_26.Thm_Scott1980_Neighborhood_paired_isComputable


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Example12 (Token zero one)
variable {β γ δ : Type*}
namespace Scott1980.Neighborhood.Exercise724
theorem _root_.solution :
    IsComputableMap (prodPresentation LTpres LTpres) LTpres
      ((postcompose notT).comp (pointwiseBin andT)
        |>.comp (paired
          (postcompose notT |>.comp (proj₀ (funSpace L Example23.T) (funSpace L Example23.T)))
          (postcompose notT |>.comp (proj₁ (funSpace L Example23.T) (funSpace L Example23.T))))) :=
  comp_isComputable
    (paired_isComputable
      (comp_isComputable (proj₀_isComputable LTpres LTpres) notT_lifted_isComputable)
      (comp_isComputable (proj₁_isComputable LTpres LTpres) notT_lifted_isComputable))
    (comp_isComputable andT_lifted_isComputable notT_lifted_isComputable)
end Scott1980.Neighborhood.Exercise724
