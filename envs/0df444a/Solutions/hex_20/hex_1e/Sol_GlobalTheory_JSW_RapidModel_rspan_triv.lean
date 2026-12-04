-- Prove2me | solution 1 for GlobalTheory.JSW.RapidModel.rspan_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:07:46.428621+00:00
-- url     : https://prove2.me/submissions/11de1f23-8521-4113-8460-b4cc9be4c2ee

import Mathlib
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_bf.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NAInterSupSSubset
import Definitions.hex_06.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerInfIntegrableOfMemRspan
import Theorems.hex_19.hex_d6.Thm_GlobalTheory_JSW_WhitModel_mspanR_triv
import Theorems.hex_91.hex_e0.Thm_GlobalTheory_JSW_rspan_eq_mspanR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.RapidModel
open GlobalTheory.CuspRep GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.JSW.RapidModel
theorem _root_.solution (ha : a ≤ 1) : rspan (CuspSub.triv E ha) = Submodule.span ℂ {fun _ => 1} := by
  rw [rspan_eq_mspanR, WhitModel.mspanR_triv]
end GlobalTheory.JSW.RapidModel
