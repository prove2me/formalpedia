-- Prove2me | solution 1 for GlobalTheory.T.etaleCohomology_field_eq_galoisCohomology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:57:08.233411+00:00
-- url     : https://prove2.me/submissions/2193648d-50cb-43ed-9296-0474d4bb0502

import Mathlib
import Definitions.hex_30.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyFieldEqGaloisCohomology
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_7f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyFieldEqGaloisCohomologyStatement
import Theorems.hex_19.hex_8e.Thm_GlobalTheory_EtC_FieldTw_field_tw_coh_eq_galois


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.EtC.B7 := by
  first | (exact @GlobalTheory.EtC.FieldTw.field_tw_coh_eq_galois) | (exact GlobalTheory.EtC.FieldTw.field_tw_coh_eq_galois) | (intros; apply GlobalTheory.EtC.FieldTw.field_tw_coh_eq_galois  <;> assumption)
end _root_.GlobalTheory.T
