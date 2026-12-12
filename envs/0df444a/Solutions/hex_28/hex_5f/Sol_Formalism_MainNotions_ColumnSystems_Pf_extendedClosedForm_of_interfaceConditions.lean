-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.extendedClosedForm_of_interfaceConditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:42:23.565376+00:00
-- url     : https://prove2.me/submissions/e17d4cb9-cb8c-4901-878b-50308a53b641

import Definitions.hex_9c.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity
import Definitions.hex_d2.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestAssumptionsOfThreeInterfaces
import Definitions.hex_c3.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestTCore
import Definitions.hex_d2.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColTop
import Definitions.hex_74.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnPolynomialCovectorZero
import Definitions.hex_d9.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials
import Theorems.hex_1e.hex_f3.Thm_Formalism_MainNotions_ColumnSystems_Pf_rest_assumptions_of_three_interfaces
import Theorems.hex_d9.hex_cf.Thm_Formalism_MainNotions_ColumnSystems_Pf_stmtEExt_of_15c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {D : Formalism.BasicNotions.D7} (h : admitted D → GrowthBoundInterfaceConditions) : ExtendedClosedForm D := stmtEExt_of_15c fun hA => rest_assumptions_of_three_interfaces hA (h hA).1 (h hA).2.1 (h hA).2.2
end Formalism.MainNotions.ColumnSystems.Pf
