-- Prove2me | solution 1 for Formalism.HN.polygon_slopes_characterization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T01:21:02.702822+00:00
-- url     : https://prove2.me/submissions/ec0192d6-6183-4649-8860-6dac04d1a85d

import Definitions.hex_a7.hex_4b.Def_Formalism_HarderNarasimhan_DegSupermodZ
import Definitions.hex_84.hex_b6.Def_Formalism_LatticeSlopes_ExistsSaturatedSlopeEqMuMax
import Definitions.hex_af.hex_15.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_ExistsSmulMemOfFinrankEq
import Definitions.hex_27.hex_7c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SatBasic
import Definitions.hex_b4.hex_4c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_FinSup
import Definitions.hex_65.hex_16.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_RatioMax
import Definitions.hex_56.hex_bd.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DegSupermod
import Definitions.hex_4d.hex_8b.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_MuChar
import Definitions.hex_3f.hex_3c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HNStep
import Definitions.hex_4e.hex_6b.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HNSlopes
import Theorems.hex_e7.hex_50.Thm_Formalism_HN_hnSlopes_of
import Theorems.hex_5d.hex_6b.Thm_Formalism_HN_degree_supermodular
import Theorems.hex_d5.hex_9e.Thm_Formalism_HN_finite_supremum_slopes
import Theorems.hex_96.hex_3a.Thm_Formalism_HN_hnStep_of
import Theorems.hex_0d.hex_d0.Thm_Formalism_HN_maximal_slope_ratio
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
universe u v w
namespace Formalism.HN
theorem _root_.solution : HNSlopes :=
  hnSlopes_of (hnStep_of degree_supermodular slope_characterization maximal_slope_ratio finite_supremum_slopes real_saturation_property
    saturation_basic_properties) slope_characterization degree_supermodular saturation_basic_properties
end Formalism.HN
