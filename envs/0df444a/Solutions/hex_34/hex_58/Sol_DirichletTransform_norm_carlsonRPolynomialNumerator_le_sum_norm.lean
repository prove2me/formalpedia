-- Prove2me | solution 1 for DirichletTransform.norm_carlsonRPolynomialNumerator_le_sum_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:35:24.071242+00:00
-- url     : https://prove2.me/submissions/b6c44b2c-e6f4-4f85-97b8-834879cfb5f4

module
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_6a.hex_9e.Def_Pochhammer_Estimates
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_e4.hex_a2.Def_Carlson_RPolynomial_SharpEstimates
public import Theorems.hex_ae.hex_3a.Thm_DirichletTransform_norm_carlsonRPolynomialNumerator_le_pochhammer

set_option autoImplicit true
@[expose] public section
open Complex Finset Polynomial Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) (b z : ι → ℂ)
    {r : ℝ} (hr : 0 ≤ r) (hz : ∀ i, ‖z i‖ ≤ r) :
    ‖carlsonRPolynomialNumerator n b z‖ ≤
      (ascPochhammer ℝ n).eval (∑ i, ‖b i‖) * r ^ n :=
  norm_carlsonRPolynomialNumerator_le_pochhammer n b z (fun _ => le_rfl) hr hz
end DirichletTransform
