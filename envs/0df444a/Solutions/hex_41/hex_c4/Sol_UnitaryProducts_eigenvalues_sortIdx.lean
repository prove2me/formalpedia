-- Prove2me | solution 1 for UnitaryProducts.eigenvalues_sortIdx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:18:59.564434+00:00
-- url     : https://prove2.me/submissions/917d213f-8e2e-4634-9433-e15cedff50a1

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl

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
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) (j : Fin (Fintype.card (Fin d))) :
    hA.eigenvalues (sortIdx d j) = hA.eigenvalues₀ j :=
  congrArg hA.eigenvalues₀ ((sortIdx d).symm_apply_apply j)
end UnitaryProducts
