-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.WA.waCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:05:21.341892+00:00
-- url     : https://prove2.me/submissions/3890eb01-fab9-44ac-8e83-87e90885bff7

import Mathlib
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
import Theorems.hex_e3.hex_3b.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG Formalism.MainNotions.Gaps.CC
namespace Formalism.MainNotions.Gaps.CC.WA
theorem _root_.solution : Surj.WACore :=
  fun _ _ _ _ _ _ _ _ _ _ σ J hσσ hθ hJ hJd v g hg D hD => wac_core σ J hσσ hθ hJ hJd v g hg D hD
end Formalism.MainNotions.Gaps.CC.WA
