-- Prove2me | solution 1 for DirichletTransform.regCarlsonR_add_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:07:34.715941+00:00
-- url     : https://prove2.me/submissions/13a5d360-a159-4652-968b-474d312867ce

module
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_cd.hex_63.Def_Carlson_RPolynomial_Binomial
public import Theorems.hex_90.hex_f2.Thm_DirichletTransform_regCarlsonR_add_const_of_mem_mvBetaConvergent
public import Theorems.hex_86.hex_9a.Thm_DirichletTransform_analyticOnNhd_eq_of_eqOn_mvBetaConvergent
public import Theorems.hex_fa.hex_41.Thm_DirichletTransform_analyticOnNhd_regCarlsonR


set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) (a : ℂ) (z b : ι → ℂ) :
    regCarlsonR n (fun i => z i + a) b =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℂ) * a ^ (n - m) * regCarlsonR m z b := by
  apply congrFun (analyticOnNhd_eq_of_eqOn_mvBetaConvergent
    (analyticOnNhd_regCarlsonR n _) ?_ ?_) b
  · intro c _
    exact Finset.analyticAt_fun_sum _ fun m _ =>
      analyticAt_const.mul (analyticOnNhd_regCarlsonR m z c (Set.mem_univ c))
  · intro c hc
    exact regCarlsonR_add_const_of_mem_mvBetaConvergent n a z hc
end DirichletTransform
