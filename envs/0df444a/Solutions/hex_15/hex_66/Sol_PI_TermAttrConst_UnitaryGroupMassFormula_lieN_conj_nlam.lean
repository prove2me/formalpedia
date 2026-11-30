-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.lieN_conj_nlam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:49:47.755736+00:00
-- url     : https://prove2.me/submissions/1b2d543c-1164-4536-9804-ce7efed09a97

import Mathlib
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Definitions.hex_65.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_SpanFrameLtSucc
import Theorems.hex_32.hex_2b.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_lieN_transport
import Theorems.hex_76.hex_26.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_maps_iff
import Theorems.hex_7b.hex_36.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_nlam_maps_Xa
import Theorems.hex_b3.hex_9e.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_isom_app
import Theorems.hex_9c.hex_4f.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_maps_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) {F : LFlag S r T} {n : S.V ≃ₗ[E] S.V}
    (hn : n ∈ NLam Λ F) {Y : S.V →ₗ[E] S.V} (hY : Y ∈ F.fl.LieN) : cg n Y ∈ F.fl.LieN :=
  lieN_transport F.fl F.fl n (isom_app hn.1.1) (fun a v => maps_iff n (nlam_maps_Xa Λ hn a) v)
    (fun v => maps_iff n (nlam_maps_X hn) v) hY
end PI.TermAttrConst.UnitaryGroupMassFormula
