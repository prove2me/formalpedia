-- Prove2me | solution 1 for DirichletTransform.sum_carlsonPartialDeriv_regCarlsonLSlit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:34:09.322776+00:00
-- url     : https://prove2.me/submissions/edb9bc94-f0bc-4061-bcba-a97c585fe3d5

module
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_f4.hex_2f.Def_Carlson_L_SlitDeriv
public import Theorems.hex_64.hex_19.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonLSlit
public import Theorems.hex_4f.hex_6a.Thm_DirichletTransform_regCarlsonLSlit_eq_sum_addDirichletUnit
public import Theorems.hex_95.hex_d2.Thm_DirichletTransform_regCarlsonRSlit_eq_sum_addDirichletUnit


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
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    ∑ i, carlsonPartialDeriv i (regCarlsonLSlit t b) z =
      t * regCarlsonLSlit (t - 1) b z + regCarlsonRSlit (t - 1) b z := by
  simp_rw [carlsonPartialDeriv_regCarlsonLSlit t b hz]
  rw [regCarlsonLSlit_eq_sum_addDirichletUnit (t - 1) b hz,
    regCarlsonRSlit_eq_sum_addDirichletUnit (t - 1) b hz,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
end DirichletTransform
