-- Prove2me | solution 1 for Scott1982.InfoSys.compOp_toElement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:27:36.89672+00:00
-- url     : https://prove2.me/submissions/eb206b23-6882-441a-968c-b193fa517458

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d0.hex_31.Def_Scott1982_Factoid76
import Theorems.hex_4c.hex_c5.Thm_Scott1982_InfoSys_pairMap_comp_fst_snd_toElement
import Theorems.hex_a4.hex_f3.Thm_Scott1982_InfoSys_compOp_uncurry
import Theorems.hex_15.hex_75.Thm_Scott1982_InfoSys_compOpUncurry_toElement
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
import Theorems.hex_c8.hex_c9.Thm_Scott1982_InfoSys_ApproximableMap_comp_toElement
import Theorems.hex_3c.hex_97.Thm_Scott1982_InfoSys_ApproximableMap_ext_iff_toElement
import Theorems.hex_8d.hex_b4.Thm_Scott1982_InfoSys_ApproximableMap_mem_toElement
import Theorems.hex_0f.hex_36.Thm_Scott1982_InfoSys_applyMap_toElement
import Theorems.hex_84.hex_33.Thm_Scott1982_InfoSys_approxMap_toElement_element_toApproxMap
attribute [local simp] Scott1982.Constructive.mem_funion
attribute [local simp] Scott1982.InfoSys.ApproximableMap.mem_toElement



set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open ApproximableMap
set_option linter.unusedSectionVars false
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β) (C : InfoSys γ)
namespace Scott1982.InfoSys
theorem _root_.solution (g : ApproximableMap B C) (f : ApproximableMap A B) :
    (compOp A B C).toElement
      (pairElements (functionSystem B C) (functionSystem A B)
        (approxMap_toElement B C g) (approxMap_toElement A B f)) =
      approxMap_toElement A C (comp g f) := by
  let Q := productSystem (functionSystem B C) (functionSystem A B)
  let gf := pairElements (functionSystem B C) (functionSystem A B)
      (approxMap_toElement B C g) (approxMap_toElement A B f)
  have huniq :
      element_toApproxMap A C ((compOp A B C).toElement gf) = comp g f := by
    refine (ext_iff_toElement _ _).2 fun x => ?_
    have hpair := pairMap_comp_fst_snd_toElement (X := C) (compOp A B C) gf x
    calc
      (element_toApproxMap A C ((compOp A B C).toElement gf)).toElement x
          = (uncurryMap Q A C (compOp A B C)).toElement (pairElements Q A gf x) := by
              simp only [uncurryMap, comp_toElement]
              rw [hpair, applyMap_toElement]
          _ = (compOpUncurry A B C).toElement (pairElements Q A gf x) := by
              rw [compOp_uncurry]
          _ = (comp g f).toElement x := compOpUncurry_toElement A B C g f x
  rw [← huniq, approxMap_toElement_element_toApproxMap]
end Scott1982.InfoSys
