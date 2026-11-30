-- Prove2me | solution 1 for GlobalTheory.CxCoh.QAtFormal.qAt_of_isIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:30:59.250767+00:00
-- url     : https://prove2.me/submissions/c22e1576-d008-43d9-a4c6-d960d73ff2c6

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_53.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourTermComplexQuasiIsoAtFormalProperties
import Theorems.hex_c1.hex_ff.Thm_GlobalTheory_CxCoh_QAtFormal_qAt_ident
import Theorems.hex_ef.hex_a0.Thm_GlobalTheory_CxCoh_QAtFormal_qAt_of_comp_retract

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.QAtFormal
universe u
variable {C : Type u} [Category.{0} C] (K : Cx C)
namespace GlobalTheory.CxCoh.QAtFormal
theorem _root_.solution {T T' : C} (a : T ⟶ T') [IsIso a] : K.QAt a :=
  qAt_of_comp_retract K a (inv a) a (IsIso.inv_hom_id a) (by rw [IsIso.hom_inv_id]; exact qAt_ident K T)
end GlobalTheory.CxCoh.QAtFormal
