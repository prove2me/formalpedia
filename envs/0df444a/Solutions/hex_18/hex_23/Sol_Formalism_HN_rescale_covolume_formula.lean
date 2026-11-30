-- Prove2me | solution 1 for Formalism.HN.rescale_covolume_formula
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T07:35:06.221054+00:00
-- url     : https://prove2.me/submissions/995aba02-cb5e-4c5d-8905-adda2c7192e9

import Definitions.hex_60.hex_4a.Def_Formalism_HarderNarasimhan_DefsPl
import Definitions.hex_84.hex_b6.Def_Formalism_LatticeSlopes_ExistsSaturatedSlopeEqMuMax
import Definitions.hex_f0.hex_f5.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PlaceSplit
import Definitions.hex_2c.hex_7d.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_GramBlock
import Definitions.hex_44.hex_c2.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DiscreteSpanOfLinIndep
import Definitions.hex_02.hex_5f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_RescaleCovol
import Theorems.hex_1d.hex_96.Thm_Formalism_HN_rescaleCovol_of
import Theorems.hex_79.hex_68.Thm_Formalism_HN_gram_block_determinant
import Theorems.hex_a3.hex_cf.Thm_Formalism_HN_place_decomposition
import Theorems.hex_e0.hex_66.Thm_Formalism_HN_place_lattice_structure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.HN
namespace Formalism.HN
theorem _root_.solution : RescaleCovol := by
  exact rescaleCovol_of place_decomposition gram_block_determinant place_lattice_structure
end Formalism.HN
