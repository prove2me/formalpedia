-- Prove2me | solution 1 for DirichletTransform.regCarlsonLContinued_aggregate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:02:37.388692+00:00
-- url     : https://prove2.me/submissions/7dcc0db7-d2d7-42a8-9896-42a0b2bbb696

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
public import Theorems.hex_ea.hex_f7.Thm_DirichletTransform_regCarlsonRContinued_aggregate


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {κ : Type*} [Fintype κ]
    {q : ι → κ} (hq : Function.Surjective q) (t : ℂ)
    {z : κ → ℂ} (hz : z ∈ carlsonRVariableDomain) (b : ι → ℂ) :
    regCarlsonLContinued t (z ∘ q) (fun i => hz (q i)) b =
      regCarlsonLContinued t z hz (stdSimplexAggregate q b) := by
  unfold regCarlsonLContinued
  congr 1
  funext s
  exact regCarlsonRContinued_aggregate hq s hz b
end DirichletTransform
