-- Prove2me | solution 1 for GlobalTheory.Contr.contrTensorModels
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:05.495468+00:00
-- url     : https://prove2.me/submissions/6ce48848-ff05-4385-907b-3e75765dfbd9

import Mathlib
import Definitions.hex_d8.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ContractionTensorModels
import Definitions.hex_ec.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TprodNeZeroOfNe
import Theorems.hex_c4.hex_a9.Thm_GlobalTheory_Contr_contrTensor
import Theorems.hex_e2.hex_d7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ContractionTensorModels_contrTensorModels_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace TensorProduct
open GlobalTheory GlobalTheory.Contr
open GlobalTheory.IndefiniteRowSideFullHecke.ContractionTensorModels
namespace GlobalTheory.Contr
theorem _root_.solution : ContrTensorModels := contrTensorModels_of contrTensor
end GlobalTheory.Contr
