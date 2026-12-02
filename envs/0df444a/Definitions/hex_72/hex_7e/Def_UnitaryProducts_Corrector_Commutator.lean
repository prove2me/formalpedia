-- Prove2me | Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
-- name    : UnitaryProducts_Corrector_Commutator
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:13:19.49649+00:00
-- url     : https://prove2.me/theorems/727ebd4b-b437-5a32-9364-d73bb55bc2e0
-- title:
--   Commutator
-- statement:
--   Definitions and structural lemmas for Commutator, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts.Corrector
section PsiSummable
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]
end PsiSummable
end UnitaryProducts.Corrector
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
noncomputable def adL (H : 𝕄) : 𝕄 →L[ℂ] 𝕄 :=
  ContinuousLinearMap.mul ℂ 𝕄 H - (ContinuousLinearMap.mul ℂ 𝕄).flip H
noncomputable def mulL (X : 𝕄) : 𝕄 →L[ℂ] 𝕄 := ContinuousLinearMap.mul ℂ 𝕄 X
noncomputable def mulR (X : 𝕄) : 𝕄 →L[ℂ] 𝕄 := (ContinuousLinearMap.mul ℂ 𝕄).flip X
end UnitaryProducts


