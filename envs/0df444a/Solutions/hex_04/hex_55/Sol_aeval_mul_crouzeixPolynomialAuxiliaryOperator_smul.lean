-- Prove2me | solution 1 for aeval_mul_crouzeixPolynomialAuxiliaryOperator_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:32:12.993437+00:00
-- url     : https://prove2.me/submissions/d0938d35-bd4f-469e-9421-0faa5f6a1d11

import Definitions.hex_77.hex_fd.Def_Operator_Crouzeix_AuxOperator
import Definitions.hex_74.hex_5e.Def_Operator_SpectralSet_Basic
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Definitions.hex_9c.hex_b4.Def_Operator_Crouzeix_PalenciaSupport
import Theorems.hex_f3.hex_09.Thm_crouzeixPolynomialAuxiliaryOperator_smul
import Theorems.hex_d4.hex_c5.Thm_mem_numericalRange
attribute [local simp] mem_numericalRange



set_option autoImplicit false
open Polynomial
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H]
omit [CompleteSpace H]
theorem _root_.solution
    (A : H →L[ℂ] H) (Omega : SmoothJordanDomain) (a : ℂ) (p : Polynomial ℂ) :
    Polynomial.aeval A (a • p) *
        crouzeixPolynomialAuxiliaryOperator A Omega (a • p) =
      (a * star a) •
        (Polynomial.aeval A p * crouzeixPolynomialAuxiliaryOperator A Omega p) := by
  rw [crouzeixPolynomialAuxiliaryOperator_smul]
  simp only [map_smul, smul_mul_smul]
