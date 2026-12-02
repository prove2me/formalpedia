-- Prove2me | solution 1 for UnitaryProducts.Paper.rounded_clock_product_eq_unitProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:33:35.57844+00:00
-- url     : https://prove2.me/submissions/c5f1e4fe-0ea7-43df-9c5a-9eddb771d912

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Theorems.hex_d0.hex_8d.Thm_UnitaryProducts_Paper_step_products_factors


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (H : ℝ → 𝕄) (T : ℝ) (N : ℕ) :
    UnitaryProducts.evol (H 1) (T/(2*N)) *
        UnitaryProducts.pieceProduct (fun _ ↦ T/N) (fun j : ℕ ↦ H (j/N)) N *
        UnitaryProducts.evol (H 0) (-(T/(2*N))) =
      UnitaryProducts.evol (H 1) (T/(2*N)) * (unitProduct (fun s ↦ (T/N) • H s) N).1 *
        UnitaryProducts.evol (H 0) (-(T/(2*N))) := by
  rw [show (unitProduct (fun s ↦ (T/N) • H s) N).1 = _ from step_products_factors H]
end UnitaryProducts.Paper
