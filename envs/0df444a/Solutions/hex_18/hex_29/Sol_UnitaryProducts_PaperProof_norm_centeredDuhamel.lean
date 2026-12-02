-- Prove2me | solution 1 for UnitaryProducts.PaperProof.norm_centeredDuhamel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:25:29.826188+00:00
-- url     : https://prove2.me/submissions/23123339-1ed9-4789-8244-ede1d76a7130

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Theorems.hex_d2.hex_de.Thm_UnitaryProducts_PaperProof_norm_centeredSymmetrize
public import Theorems.hex_70.hex_36.Thm_UnitaryProducts_PaperProof_centeredDuhamel_eq_centeredSymmetrize

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {Θ : 𝕄} (hΘ : Θ.IsHermitian) (Ωd : 𝕄) :
    ‖centeredDuhamel Θ Ωd‖ = ‖evolDeriv Θ Ωd‖ := by
  rw [centeredDuhamel_eq_centeredSymmetrize, norm_centeredSymmetrize hΘ]
end UnitaryProducts.PaperProof
