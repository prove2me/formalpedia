-- Prove2me | solution 1 for QEC.Coding.AlgebraicGeometry.FunctionFieldDifferential.differentialGenerator_order_rationalEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T19:05:55.527968+00:00
-- url     : https://prove2.me/submissions/39f69fa4-222c-44f3-9aeb-bf956b916f39

import Definitions.hex_71.hex_4f.Def_QEC_Coding_AlgebraicGeometry_Differentials_ParameterDifferentialOrder
import Definitions.hex_8d.hex_46.Def_QEC_Coding_AlgebraicGeometry_Differentials_RatFuncDifferentialOrder
import Definitions.hex_71.hex_35.Def_QEC_Coding_AlgebraicGeometry_Differentials_RationalDifferentialTransport
import Theorems.hex_f4.hex_7a.Thm_QEC_Coding_AlgebraicGeometry_FunctionFieldDifferential_functionFieldDerivation_rationalEquiv
import Theorems.hex_27.hex_fe.Thm_QEC_Coding_AlgebraicGeometry_Divisor_degree_zero
import Theorems.hex_7c.hex_30.Thm_QEC_Coding_AlgebraicGeometry_FunctionFieldDifferential_differentialGenerator_order_of_order_one_or_neg_one
import Theorems.hex_c0.hex_3c.Thm_QEC_Coding_AlgebraicGeometry_FunctionFieldDifferential_functionFieldDifferentialGenerator_ne_zero
import Theorems.hex_66.hex_43.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_coe_constantsToValuationRing
import Theorems.hex_4c.hex_c6.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_coe_rationalAdicPolynomialToValuationRing
import Theorems.hex_74.hex_ea.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_order_mul
import Theorems.hex_3d.hex_65.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_order_uniformizer
import Theorems.hex_7c.hex_64.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_rationalAdicResidueEquiv_mk
import Theorems.hex_ed.hex_92.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_rationalPlaceEquiv_apply_none
import Theorems.hex_dc.hex_b9.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_rationalPlaceEquiv_apply_some
import Theorems.hex_21.hex_16.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_repackageEquiv_order
import Theorems.hex_d9.hex_8c.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_repackageEquiv_valuation
import Theorems.hex_5a.hex_f7.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_repackage_valuation
import Theorems.hex_63.hex_f7.Thm_QEC_Coding_AlgebraicGeometry_RatFuncDerivation_rationalDerivationEquiv_apply
import Theorems.hex_a6.hex_dd.Thm_QEC_Coding_AlgebraicGeometry_RatFuncDerivation_rationalDerivationEquiv_symm_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.Divisor.degree_zero
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.coe_constantsToValuationRing
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.coe_rationalAdicPolynomialToValuationRing
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.rationalAdicResidueEquiv_mk
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.rationalPlaceEquiv_apply_none
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.rationalPlaceEquiv_apply_some
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.repackageEquiv_order
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.repackageEquiv_valuation
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.repackage_valuation
attribute [local simp] QEC.Coding.AlgebraicGeometry.RatFuncDerivation.rationalDerivationEquiv_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.RatFuncDerivation.rationalDerivationEquiv_symm_apply



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.FunctionFieldDifferential
noncomputable section
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [Algebra.IsSeparable (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
variable [Finite k]
namespace QEC.Coding.AlgebraicGeometry.FunctionFieldDifferential
theorem _root_.solution
    (e : RatFunc k ≃ₐ[k] K) (P : GlobalPlace k K)
    (R : GlobalPlace k (RatFunc k)) (horder : ∀ f, P.order (e f) = R.order f) :
    ∃ _hd : functionFieldDerivation (k := k) (e RatFunc.X) ≠ 0,
      differentialOrder P (functionFieldDifferentialGenerator (k := k) (F := K))
        functionFieldDifferentialGenerator_ne_zero =
      differentialOrder R (functionFieldDifferentialGenerator (k := k) (F := RatFunc k))
        functionFieldDifferentialGenerator_ne_zero -
      P.order (functionFieldDerivation (k := k) (e RatFunc.X)) := by
  let t := R.uniformizer
  have ht : t ≠ 0 := by
    intro hz
    have h := R.order_uniformizer
    change R.order t = 1 at h
    rw [hz] at h
    simp [GlobalPlace.order] at h
  have het : e t ≠ 0 := (map_ne_zero e).mpr ht
  have hRt : R.order t = 1 := R.order_uniformizer
  have hPt : P.order (e t) = 1 := (horder t).trans hRt
  obtain ⟨hdr, hr⟩ := differentialGenerator_order_of_order_one_or_neg_one R t ht (.inl hRt)
  obtain ⟨hdp, hp⟩ := differentialGenerator_order_of_order_one_or_neg_one P (e t) het (.inl hPt)
  have hdx : functionFieldDerivation (k := k) (e RatFunc.X) ≠ 0 := by
    intro hz
    exact hdp (by rw [functionFieldDerivation_rationalEquiv e t, hz, mul_zero])
  refine ⟨hdx, ?_⟩
  rw [functionFieldDerivation_rationalEquiv e t,
    P.order_mul ((map_ne_zero e).mpr hdr) hdx, horder, horder] at hp
  rw [hp, hr]
  ring
end QEC.Coding.AlgebraicGeometry.FunctionFieldDifferential
