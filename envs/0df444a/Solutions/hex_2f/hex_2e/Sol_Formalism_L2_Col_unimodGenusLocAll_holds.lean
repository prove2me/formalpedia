-- Prove2me | solution 1 for Formalism.L2.Col.unimodGenusLocAll_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:12:09.659788+00:00
-- url     : https://prove2.me/submissions/65e1cc91-9561-4c25-a88a-108a59e5b6f9

import Mathlib
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_9a.hex_a6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnimodGenus
import Definitions.hex_46.hex_39.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FinalW
import Definitions.hex_a3.hex_25.Def_Formalism_LocalToGlobal_Columns_InputsGenus
import Theorems.hex_40.hex_68.Thm_unimodular_genus_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField
namespace Formalism.L2.Col
theorem _root_.solution : UnimodGenusLocAll := unimodular_genus_unique
end Formalism.L2.Col
