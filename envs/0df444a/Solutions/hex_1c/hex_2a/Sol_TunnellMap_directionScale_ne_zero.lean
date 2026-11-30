-- Prove2me | solution 1 for TunnellMap.directionScale_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:19:51.074834+00:00
-- url     : https://prove2.me/submissions/78599973-3f81-4b76-bddd-ad94c514a254

import Definitions.hex_45.hex_ea.Def_TunnellMap_AffineLattice
import Definitions.hex_a4.hex_52.Def_TunnellMap_Antipodal
import Definitions.hex_a4.hex_0b.Def_TunnellMap_PrimitiveDirection
import Theorems.hex_4c.hex_45.Thm_TunnellMap_polynomialTriple_neg
import Theorems.hex_01.hex_72.Thm_TunnellMap_triplePolynomial_coeff_zero
import Theorems.hex_e4.hex_ac.Thm_TunnellMap_triplePolynomial_coeff_one
import Theorems.hex_da.hex_cb.Thm_TunnellMap_triplePolynomial_coeff_two
import Theorems.hex_02.hex_7b.Thm_TunnellMap_polynomialTriple_triplePolynomial
import Theorems.hex_9e.hex_fa.Thm_TunnellMap_triplePolynomial_negTriple
import Theorems.hex_14.hex_4f.Thm_TunnellMap_triplePolynomial_vsmul
import Theorems.hex_e6.hex_6b.Thm_TunnellMap_tripleContent_negTriple
import Theorems.hex_a3.hex_3c.Thm_TunnellMap_primitivePartTriple_negTriple
import Theorems.hex_71.hex_81.Thm_TunnellMap_primitivePartTriple_two_vsmul
import Theorems.hex_90.hex_c3.Thm_TunnellMap_tripleContent_ne_zero
import Theorems.hex_c1.hex_be.Thm_TunnellMap_tripleContent_primitivePartTriple
import Theorems.hex_84.hex_49.Thm_TunnellMap_tripleContent_orientDirection
import Theorems.hex_46.hex_de.Thm_TunnellMap_tripleContent_primitiveDirection
import Theorems.hex_0d.hex_ec.Thm_TunnellMap_primitiveDirection_idem
import Theorems.hex_83.hex_a4.Thm_TunnellMap_primitiveDirection_negTriple
import Theorems.hex_53.hex_c2.Thm_TunnellMap_primitiveDirection_two_vsmul
import Theorems.hex_24.hex_df.Thm_TunnellMap_dot_tau
import Theorems.hex_9a.hex_89.Thm_TunnellMap_evenEquiv_apply
import Theorems.hex_ba.hex_cc.Thm_TunnellMap_evenEquiv_symm_apply
import Theorems.hex_10.hex_07.Thm_TunnellMap_qForm_aLift
import Theorems.hex_4a.hex_52.Thm_TunnellMap_qForm_bLift
import Theorems.hex_52.hex_0c.Thm_TunnellMap_qForm_tau
attribute [local simp] TunnellMap.dot_tau
attribute [local simp] TunnellMap.evenEquiv_apply
attribute [local simp] TunnellMap.evenEquiv_symm_apply
attribute [local simp] TunnellMap.qForm_aLift
attribute [local simp] TunnellMap.qForm_bLift
attribute [local simp] TunnellMap.qForm_tau


attribute [local simp] TunnellMap.polynomialTriple_neg
attribute [local simp] TunnellMap.triplePolynomial_coeff_zero
attribute [local simp] TunnellMap.triplePolynomial_coeff_one
attribute [local simp] TunnellMap.triplePolynomial_coeff_two
attribute [local simp] TunnellMap.polynomialTriple_triplePolynomial
attribute [local simp] TunnellMap.triplePolynomial_negTriple
attribute [local simp] TunnellMap.triplePolynomial_vsmul
attribute [local simp] TunnellMap.tripleContent_negTriple
attribute [local simp] TunnellMap.primitivePartTriple_negTriple
attribute [local simp] TunnellMap.primitivePartTriple_two_vsmul
attribute [local simp] TunnellMap.tripleContent_primitivePartTriple
attribute [local simp] TunnellMap.tripleContent_orientDirection
attribute [local simp] TunnellMap.tripleContent_primitiveDirection
attribute [local simp] TunnellMap.primitiveDirection_idem
attribute [local simp] TunnellMap.primitiveDirection_negTriple
attribute [local simp] TunnellMap.primitiveDirection_two_vsmul

set_option autoImplicit true
open TunnellMap
open Polynomial
namespace TunnellMap
theorem _root_.solution {v : Triple} (hv : v ≠ ⟨0, 0, 0⟩) :
    directionScale v ≠ 0 := by
  by_cases h : FirstNonzeroPositive (primitivePartTriple v) <;>
    simp [directionScale, h, tripleContent_ne_zero hv]
end TunnellMap
