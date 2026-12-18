-- Prove2me | solution 1 for GlobalTheory.LambdaValuationPowers.mul_mem_cob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T11:56:05.806309+00:00
-- url     : https://prove2.me/submissions/c990a509-8cf4-4aba-ac96-38b6f59bf6f9

import Mathlib
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_ac.hex_6b.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ValuationIntCastLtOneIff
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsEqSubOfMemCob
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_c5.hex_db.Thm_Formalism_L2_SG_Pf_RedBasicsPf_smul_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open GlobalTheory GlobalTheory.LambdaValuationPowers
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
variable {c : Coef l} {A : ValuationSubring Ω} {j : Ω →+* Qbar l}
namespace GlobalTheory.LambdaValuationPowers
theorem _root_.solution {f : G ℚ Ω → Qbar l} (hf : f ∈ cob c A j) {a : Qbar l} (ha : a ∈ c.O) :
    (fun s => a * f s) ∈ cob c A j :=
  (cob c A j).smul_mem ⟨a, ha⟩ hf
end GlobalTheory.LambdaValuationPowers
