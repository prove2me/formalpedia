-- Prove2me | solution 1 for Formalism.HN.polygon_worked_example
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T16:55:07.086607+00:00
-- url     : https://prove2.me/submissions/86c1cc43-a8b9-40e6-85f8-a2455d90ffaa

import Definitions.hex_a7.hex_4b.Def_Formalism_HarderNarasimhan_DegSupermodZ
import Definitions.hex_27.hex_7c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SatBasic
import Definitions.hex_4e.hex_6b.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HNSlopes
import Definitions.hex_84.hex_b6.Def_Formalism_LatticeSlopes_ExistsSaturatedSlopeEqMuMax
import Definitions.hex_54.hex_10.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Example
import Theorems.hex_2e.hex_66.Thm_Formalism_HN_example_of
import Theorems.hex_5d.hex_6b.Thm_Formalism_HN_degree_supermodular
import Theorems.hex_d5.hex_9e.Thm_Formalism_HN_finite_supremum_slopes
import Theorems.hex_96.hex_3a.Thm_Formalism_HN_hnStep_of
import Theorems.hex_0d.hex_d0.Thm_Formalism_HN_maximal_slope_ratio
import Theorems.hex_19.hex_ff.Thm_Formalism_HN_polygon_slopes_characterization
import Theorems.hex_f3.hex_b4.Thm_Formalism_HN_real_saturation_property
import Theorems.hex_5c.hex_cf.Thm_Formalism_HN_saturation_basic_properties
import Theorems.hex_70.hex_a9.Thm_Formalism_HN_slope_characterization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
noncomputable section
open Formalism Formalism.HN
open PolygonExample
local notation "ρx" => AddMonoidHom.id E2
namespace Formalism.HN
theorem _root_.solution : Example := example_of slope_characterization
  (hnStep_of degree_supermodular slope_characterization maximal_slope_ratio finite_supremum_slopes real_saturation_property saturation_basic_properties)
  polygon_slopes_characterization
end Formalism.HN
