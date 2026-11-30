-- Prove2me | solution 1 for DirichletTransform.carlsonEulerPoissonOperator_carlsonLSlit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:57:20.824442+00:00
-- url     : https://prove2.me/submissions/27d638ec-ce92-4695-9529-40e0710ea9d6

module
public import Definitions.hex_f4.hex_2f.Def_Carlson_L_SlitDeriv
public import Definitions.hex_9c.hex_cd.Def_Carlson_L_EulerPoisson
public import Theorems.hex_d2.hex_34.Thm_DirichletTransform_carlsonEulerPoissonOperator_regCarlsonLSlit
public import Theorems.hex_4a.hex_3e.Thm_DirichletTransform_carlsonEulerPoissonOperator_const_mul


set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i j : ι) :
    carlsonEulerPoissonOperator i j b z (carlsonLSlit t b) = 0 := by
  change carlsonEulerPoissonOperator i j b z
    (fun w => Gamma (∑ k, b k) * regCarlsonLSlit t b w) = 0
  rw [carlsonEulerPoissonOperator_const_mul,
    carlsonEulerPoissonOperator_regCarlsonLSlit t b hz i j, mul_zero]
end DirichletTransform
