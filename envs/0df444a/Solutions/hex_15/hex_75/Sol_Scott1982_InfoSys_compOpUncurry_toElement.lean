-- Prove2me | solution 1 for Scott1982.InfoSys.compOpUncurry_toElement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:23:42.790266+00:00
-- url     : https://prove2.me/submissions/cb2a923e-9400-47c1-9e65-21f5b303a9b6

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d0.hex_31.Def_Scott1982_Factoid76
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
import Theorems.hex_a5.hex_2c.Thm_Scott1982_InfoSys_ApproximableMap_comp_fstMap_pairMap
import Theorems.hex_cc.hex_fc.Thm_Scott1982_InfoSys_ApproximableMap_comp_sndMap_pairMap
import Theorems.hex_c8.hex_c9.Thm_Scott1982_InfoSys_ApproximableMap_comp_toElement
import Theorems.hex_a2.hex_97.Thm_Scott1982_InfoSys_ApproximableMap_element_eq_of_fst_snd
import Theorems.hex_8d.hex_b4.Thm_Scott1982_InfoSys_ApproximableMap_mem_toElement
import Theorems.hex_0f.hex_36.Thm_Scott1982_InfoSys_applyMap_toElement
import Theorems.hex_87.hex_44.Thm_Scott1982_InfoSys_element_toApproxMap_approxMap_toElement
import Theorems.hex_73.hex_fd.Thm_Scott1982_InfoSys_fstMap_pairElements
import Theorems.hex_00.hex_b1.Thm_Scott1982_InfoSys_sndMap_pairElements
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
theorem _root_.solution (g : ApproximableMap B C) (f : ApproximableMap A B)
    (x : A.Element) :
    (compOpUncurry A B C).toElement
      (pairElements (productSystem (functionSystem B C) (functionSystem A B)) A
        (pairElements (functionSystem B C) (functionSystem A B)
          (approxMap_toElement B C g) (approxMap_toElement A B f))
        x) =
      (comp g f).toElement x := by
  let Q := productSystem (functionSystem B C) (functionSystem A B)
  let gf := pairElements (functionSystem B C) (functionSystem A B)
      (approxMap_toElement B C g) (approxMap_toElement A B f)
  have hinner :
      (pairMap (functionSystem A B) A
          (comp (sndMap (functionSystem B C) (functionSystem A B)) (fstMap Q A))
          (sndMap Q A)).toElement
        (pairElements Q A gf x) =
      pairElements (functionSystem A B) A (approxMap_toElement A B f) x := by
    refine element_eq_of_fst_snd (functionSystem A B) A _ _ ?_ ?_
    · have hL :
          (fstMap (functionSystem A B) A).toElement
            ((pairMap (functionSystem A B) A
                (comp (sndMap (functionSystem B C) (functionSystem A B)) (fstMap Q A))
                (sndMap Q A)).toElement
              (pairElements Q A gf x)) =
          approxMap_toElement A B f := by
        rw [← comp_toElement, comp_fstMap_pairMap, comp_toElement, fstMap_pairElements,
          sndMap_pairElements]
      exact hL.trans (fstMap_pairElements (functionSystem A B) A _ _).symm
    · have hL :
          (sndMap (functionSystem A B) A).toElement
            ((pairMap (functionSystem A B) A
                (comp (sndMap (functionSystem B C) (functionSystem A B)) (fstMap Q A))
                (sndMap Q A)).toElement
              (pairElements Q A gf x)) =
          x := by
        rw [← comp_toElement, comp_sndMap_pairMap, sndMap_pairElements]
      exact hL.trans (sndMap_pairElements (functionSystem A B) A _ _).symm
  have hf :
      (comp (applyMap (B := A) (C := B))
        (pairMap (functionSystem A B) A
          (comp (sndMap (functionSystem B C) (functionSystem A B)) (fstMap Q A))
          (sndMap Q A))).toElement
        (pairElements Q A gf x) =
      f.toElement x := by
    rw [comp_toElement, hinner, applyMap_toElement, element_toApproxMap_approxMap_toElement]
  have houter :
      (pairMap (functionSystem B C) B
          (comp (fstMap (functionSystem B C) (functionSystem A B)) (fstMap Q A))
          (comp (applyMap (B := A) (C := B))
            (pairMap (functionSystem A B) A
              (comp (sndMap (functionSystem B C) (functionSystem A B)) (fstMap Q A))
              (sndMap Q A)))).toElement
        (pairElements Q A gf x) =
      pairElements (functionSystem B C) B (approxMap_toElement B C g) (f.toElement x) := by
    refine element_eq_of_fst_snd (functionSystem B C) B _ _ ?_ ?_
    · have hL :
          (fstMap (functionSystem B C) B).toElement
            ((pairMap (functionSystem B C) B
                (comp (fstMap (functionSystem B C) (functionSystem A B)) (fstMap Q A))
                (comp (applyMap (B := A) (C := B))
                  (pairMap (functionSystem A B) A
                    (comp (sndMap (functionSystem B C) (functionSystem A B)) (fstMap Q A))
                    (sndMap Q A)))).toElement
              (pairElements Q A gf x)) =
          approxMap_toElement B C g := by
        rw [← comp_toElement, comp_fstMap_pairMap, comp_toElement, fstMap_pairElements,
          fstMap_pairElements]
      exact hL.trans (fstMap_pairElements (functionSystem B C) B _ _).symm
    · have hL :
          (sndMap (functionSystem B C) B).toElement
            ((pairMap (functionSystem B C) B
                (comp (fstMap (functionSystem B C) (functionSystem A B)) (fstMap Q A))
                (comp (applyMap (B := A) (C := B))
                  (pairMap (functionSystem A B) A
                    (comp (sndMap (functionSystem B C) (functionSystem A B)) (fstMap Q A))
                    (sndMap Q A)))).toElement
              (pairElements Q A gf x)) =
          f.toElement x := by
        rw [← comp_toElement, comp_sndMap_pairMap, hf]
      exact hL.trans (sndMap_pairElements (functionSystem B C) B _ _).symm
  simp only [compOpUncurry, comp_toElement]
  rw [houter, applyMap_toElement, element_toApproxMap_approxMap_toElement]
end Scott1982.InfoSys
