-- Prove2me | solution 1 for OAI.SevenEighths.HeckeCoordinates.coordinateQuotientHom_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T22:46:14.318206+00:00
-- url     : https://prove2.me/submissions/2986f59e-963b-41d5-b35c-693eef3043bc

import Definitions.hex_e8.hex_0b.Def_OAI_NumberTheory_DirichletL_Hecke_Family
import Mathlib.Data.ZMod.Basic
import Definitions.hex_d5.hex_25.Def_OAI_NumberTheory_DirichletL_Hecke_Coordinates
import Theorems.hex_e5.hex_f9.Thm_OAI_SevenEighths_HeckeCoordinates_coordinateElement_surjective
import Theorems.hex_61.hex_2b.Thm_OAI_SevenEighths_HeckeCoordinates_coordinateQuotientHom_intCast
import Theorems.hex_4b.hex_48.Thm_OAI_SevenEighths_EisensteinTheta_parityPair_k
import Theorems.hex_55.hex_c2.Thm_OAI_SevenEighths_HeckeFamily_elementCoeff_one
import Theorems.hex_72.hex_63.Thm_OAI_SevenEighths_HeckeTheta_pair_k
import Theorems.hex_02.hex_6f.Thm_OAI_SevenEighths_ThetaProduct_rectangularPair_k
attribute [local simp] OAI.SevenEighths.EisensteinTheta.parityPair_k
attribute [local simp] OAI.SevenEighths.HeckeFamily.elementCoeff_one
attribute [local simp] OAI.SevenEighths.HeckeTheta.pair_k
attribute [local simp] OAI.SevenEighths.ThetaProduct.rectangularPair_k


attribute [local simp] OAI.SevenEighths.HeckeCoordinates.coordinateQuotientHom_intCast

set_option autoImplicit false
open OAI
noncomputable section
open OAI.SevenEighths OAI.SevenEighths.HeckeCoordinates
open HeckeFamily
namespace OAI.SevenEighths.HeckeCoordinates
theorem _root_.solution (χ : Character) :
    Function.Surjective (coordinateQuotientHom χ) := by
  intro x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨⟨a,b⟩, hab⟩ := coordinateElement_surjective z
  change coordinateElement a b = z at hab
  exact ⟨(a,b), by rw [coordinateQuotientHom_intCast, hab]⟩
end OAI.SevenEighths.HeckeCoordinates
