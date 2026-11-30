-- Prove2me | solution 1 for ThreeSum.BlockEncoding.leftSubset_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:25:56.16196+00:00
-- url     : https://prove2.me/submissions/81517bef-718f-4a14-89e1-43fee2166bd0

import Definitions.hex_d9.hex_c1.Def_Submission_ThreeSum_BlockRows
import Definitions.hex_48.hex_1b.Def_Submission_ThreeSum_RawPrefixCounts
import Definitions.hex_6f.hex_41.Def_Submission_ThreeSum_BlockEncoding
import Theorems.hex_ae.hex_70.Thm_ThreeSum_BlockRows_flat_card_of_balance
import Theorems.hex_5b.hex_8d.Thm_ThreeSum_LocalGraph_edge_data


set_option autoImplicit false
open ThreeSum ThreeSum.BlockEncoding
set_option maxRecDepth 8000
open Finset
open scoped BigOperators
open GlobalEncoding LocalGraph LocalCoverBounds RawIncidences BlockRows
namespace ThreeSum.BlockEncoding
theorem _root_.solution {h J : ℕ} (t : ChoiceTuple h J) :
    (leftSubset t).card = J * h := flat_card_of_balance _ (fun i => (edge_data (edge (t i))).1)
end ThreeSum.BlockEncoding
