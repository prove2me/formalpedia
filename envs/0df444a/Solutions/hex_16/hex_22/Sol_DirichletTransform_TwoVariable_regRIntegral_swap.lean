-- Prove2me | solution 1 for DirichletTransform.TwoVariable.regRIntegral_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:45.936645+00:00
-- url     : https://prove2.me/submissions/3143ff68-026c-4ba3-a224-68e836161604

module
public import Definitions.hex_9a.hex_5b.Def_Carlson_TwoVariable_R_Basic
public import Definitions.hex_f6.hex_b0.Def_Carlson_TwoVariable_RPolynomial_Basic
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_cf.hex_83.Def_Carlson_TwoVariable_R
public import Theorems.hex_af.hex_8f.Thm_DirichletTransform_regCarlsonDirichletAverage_perm


set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (t b₀ b₁ z₀ z₁ : ℂ) :
    regRIntegral t b₁ b₀ z₁ z₀ = regRIntegral t b₀ b₁ z₀ z₁ := by
  have h := regCarlsonDirichletAverage_perm (pair b₀ b₁) (pair z₀ z₁)
    (fun w => w ^ t) (Equiv.swap 0 1)
  rw [show pair b₀ b₁ ∘ Equiv.swap 0 1 = pair b₁ b₀ by
      funext i; fin_cases i <;> rfl,
    show pair z₀ z₁ ∘ Equiv.swap 0 1 = pair z₁ z₀ by
      funext i; fin_cases i <;> rfl] at h
  exact h
end DirichletTransform.TwoVariable
