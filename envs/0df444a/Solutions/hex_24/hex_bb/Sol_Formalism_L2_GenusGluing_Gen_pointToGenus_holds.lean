-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.pointToGenus_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:49.641664+00:00
-- url     : https://prove2.me/submissions/67971700-347b-403e-8321-99ccd057943b

import Definitions.hex_78.hex_37.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_CommensurableHolds
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Definitions.hex_17.hex_f2.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_AsmOfMemComplF
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_28.hex_39.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_LocalAdelicEquivHolds
import Theorems.hex_00.hex_1a.Thm_Formalism_L2_GenusGluing_Gen_idempotentCalculation_holds
import Theorems.hex_9f.hex_e7.Thm_Formalism_L2_GenusGluing_Gen_idempotentDenominator_holds
import Theorems.hex_23.hex_88.Thm_Formalism_L2_GenusGluing_Gen_localEquality_holds
import Theorems.hex_36.hex_0b.Thm_Formalism_L2_GenusGluing_Gen_memLocalizedStd_holds
import Theorems.hex_25.hex_3e.Thm_Formalism_L2_GenusGluing_Gen_pointToGenus_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution : PointToGenus :=
  pointToGenus_of localEquality_holds memLocalizedStd_holds idempotentDenominator_holds idempotentCalculation_holds
end Formalism.L2.GenusGluing.Gen
