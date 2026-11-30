-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_steenrod_prism_homotopy_of_acyclic_alexander_whitney
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:49:24.578204+00:00
-- url     : https://prove2.me/submissions/a13599c4-906c-474e-90cf-53af6c0249b3

import Definitions.hex_47.hex_ff.Def_Development_EtaleCohomology_TateTwists_SteenrodPrismChainDifferentialSquaredEqZeroOfEta
import Definitions.hex_3c.hex_03.Def_Development_EtaleCohomology_TateTwists_PrismBoundaryMapSquareZeroHolds
import Definitions.hex_76.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleSteenrodPrismHomotopyOfAcyclicAlexanderWhit
import Theorems.hex_57.hex_dc.Thm_LateralTheory_EtaleFoundations_SteenPf_prism_boundary_map_square_zero_holds
import Theorems.hex_08.hex_7e.Thm_LateralTheory_EtaleFoundations_SteenPf_steenrod_prism_chain_differential_squared_eq_zero_of_etale
import Theorems.hex_97.hex_c8.Thm_LateralTheory_EtaleFoundations_etale_prism_alexander_whitney_homotopy_of_relations


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open LateralTheory.EtaleFoundations.SteenPf
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (hA : leaf_acyc) (hAW : leaf_aw) (hWA : leaf_wa) :
    LateralTheory.EtaleFoundations.PrismAlexanderWhitneySwapChainHomotopy :=
  LateralTheory.EtaleFoundations.etale_prism_alexander_whitney_homotopy_of_relations hA steenrod_prism_chain_differential_squared_eq_zero_of_etale prism_boundary_map_square_zero_holds hAW hWA
end LateralTheory.EtaleFoundations
