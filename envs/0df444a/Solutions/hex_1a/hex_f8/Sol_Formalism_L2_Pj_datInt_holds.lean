-- Prove2me | solution 1 for Formalism.L2.Pj.datInt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:07:30.260126+00:00
-- url     : https://prove2.me/submissions/604cc664-1503-4a3b-a721-67b46adc2bca

import Definitions.hex_97.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatumOfRecordSignature
import Definitions.hex_c4.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_SumEmbeddingsEq
import Definitions.hex_16.hex_a1.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatMat
import Definitions.hex_a2.hex_d3.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatTheta
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
import Theorems.hex_8e.hex_0f.Thm_Formalism_L2_Pj_datInt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions ComplexConjugate Matrix Formalism.L2.Pj.DatLin
open scoped TensorProduct
attribute [local instance] Formalism.L2.Pj.instStarDat
attribute [local instance] Classical.propDecidable
attribute [local semireducible] thW

namespace Formalism.L2.Pj
theorem _root_.solution (D : D7) (j : ℕ) : DatInt D j :=
  datInt_of Formalism.IndefR.Fin.factPrincipalDatum D j
end Formalism.L2.Pj
