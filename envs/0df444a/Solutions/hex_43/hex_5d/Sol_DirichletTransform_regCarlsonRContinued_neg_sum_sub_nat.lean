-- Prove2me | solution 1 for DirichletTransform.regCarlsonRContinued_neg_sum_sub_nat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:50:40.155765+00:00
-- url     : https://prove2.me/submissions/d8f96a91-b7c7-4c82-a832-f018051a86f6

module
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
public import Definitions.hex_09.hex_25.Def_Carlson_R_IntegerParameters
public import Theorems.hex_a7.hex_7a.Thm_DirichletTransform_regCarlsonRContinued_euler
public import Theorems.hex_e1.hex_de.Thm_DirichletTransform_regCarlsonRContinued_natCast


set_option autoImplicit true
@[expose] public section
open Complex Polynomial ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι]
namespace DirichletTransform
theorem _root_.solution (N : ℕ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRContinued (-(∑ i, b i) - N) z hz b =
      (∏ i, z i ^ (-b i)) * regCarlsonR N (fun i => (z i)⁻¹) b := by
  rw [regCarlsonRContinued_euler,
    show -(∑ i, b i) - (-(∑ i, b i) - N) = (N : ℂ) by ring,
    regCarlsonRContinued_natCast]
end DirichletTransform
