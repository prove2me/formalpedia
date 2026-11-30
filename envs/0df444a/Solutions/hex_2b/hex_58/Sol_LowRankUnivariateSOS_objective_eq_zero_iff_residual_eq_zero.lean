-- Prove2me | solution 1 for LowRankUnivariateSOS.objective_eq_zero_iff_residual_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T03:58:22.163136+00:00
-- url     : https://prove2.me/submissions/52ec2769-9f5e-49ef-8601-162d654b6b4d

import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Definitions.hex_e7.hex_e6.Def_LowRankUnivariateSOS_PolynomialModel
import Definitions.hex_2f.hex_42.Def_LowRankUnivariateSOS_Socp
import Theorems.hex_6f.hex_69.Thm_LowRankUnivariateSOS_dot_add_left
import Theorems.hex_ed.hex_9f.Thm_LowRankUnivariateSOS_dot_add_right
import Theorems.hex_f9.hex_a3.Thm_LowRankUnivariateSOS_dot_smul_left
import Theorems.hex_3b.hex_cb.Thm_LowRankUnivariateSOS_dot_smul_right
import Theorems.hex_8e.hex_e9.Thm_LowRankUnivariateSOS_dot_zero_left
import Theorems.hex_f1.hex_5a.Thm_LowRankUnivariateSOS_dot_zero_right
import Theorems.hex_d4.hex_f5.Thm_LowRankUnivariateSOS_dot_neg_left
import Theorems.hex_12.hex_03.Thm_LowRankUnivariateSOS_dot_neg_right
import Theorems.hex_d5.hex_da.Thm_LowRankUnivariateSOS_A_self_eq_sigma2
attribute [local simp] LowRankUnivariateSOS.dot_add_left
attribute [local simp] LowRankUnivariateSOS.dot_add_right
attribute [local simp] LowRankUnivariateSOS.dot_smul_left
attribute [local simp] LowRankUnivariateSOS.dot_smul_right
attribute [local simp] LowRankUnivariateSOS.dot_zero_left
attribute [local simp] LowRankUnivariateSOS.dot_zero_right
attribute [local simp] LowRankUnivariateSOS.dot_neg_left
attribute [local simp] LowRankUnivariateSOS.dot_neg_right
attribute [local simp] LowRankUnivariateSOS.A_self_eq_sigma2

set_option autoImplicit true
noncomputable section
open LowRankUnivariateSOS
variable {B : DotForm} [Fact B.toQuadraticMap.PosDef]
namespace LowRankUnivariateSOS
theorem _root_.solution {p : Poly} {u : UPair} :
    objective B p u = 0 ↔ residual p u = 0 := by
  have hani : B.toQuadraticMap.Anisotropic :=
    (Fact.out : B.toQuadraticMap.PosDef).anisotropic
  constructor
  · intro h
    exact (QuadraticMap.Anisotropic.eq_zero_iff hani).mp (by
      simpa [objective, LinearMap.BilinMap.toQuadraticMap_apply] using h)
  · intro h
    simp [objective, h]
end LowRankUnivariateSOS
