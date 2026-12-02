-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frameMult_positive_power_series
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:55:23.808461+00:00
-- url     : https://prove2.me/submissions/8372fba6-fec4-4919-92d1-cb018bfe5dfc

module
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Theorems.hex_92.hex_cc.Thm_UnitaryProducts_Corrector_frameMult_eq_frameCoeff_series


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) :
    frameMult x = ∑' n : ℕ, frameCoeff n * x ^ n :=
  frameMult_eq_frameCoeff_series hx
end UnitaryProducts.PaperProof
