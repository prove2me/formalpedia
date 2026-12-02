-- Prove2me | solution 1 for UnitaryProducts.abs_eigenvalues_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:21:57.192151+00:00
-- url     : https://prove2.me/submissions/1c944208-9f25-40a0-b36c-0591d1d3a472

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Theorems.hex_94.hex_98.Thm_P2M_UnitaryProducts_abs_eigenvalues__sub_le_041c893475e0

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open Finset Matrix Module
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
local notation "𝔼" => EuclideanSpace ℂ (Fin d)
namespace UnitaryProducts
theorem _root_.solution {A B : 𝕄} (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin d) :
    |hA.eigenvalues i - hB.eigenvalues i| ≤ ‖A - B‖ :=
  abs_eigenvalues₀_sub_le hA hB ((sortIdx d).symm i)
end UnitaryProducts
