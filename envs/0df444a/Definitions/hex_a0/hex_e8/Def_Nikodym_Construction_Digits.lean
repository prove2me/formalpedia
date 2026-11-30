-- Prove2me | Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
-- name    : Nikodym_Construction_Digits
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:43:07.56961+00:00
-- url     : https://prove2.me/theorems/a0e8b1fc-8ccf-54a0-bfef-075fef131ada
-- title:
--   Digits
-- statement:
--   Definitions and structural lemmas for Digits, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Digits.lean

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
namespace Nikodym
namespace Scaffold
section Decoding
variable {R ι : Type*} [CommRing R] [Fintype ι] {σ : ι → R →+* ℝ}
end Decoding
section DecodingScaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
end DecodingScaffold
section Weights
def D {k : ℕ} (Q : Fin k → ℕ) (i : Fin k) : ℕ := ∏ j ∈ Finset.univ.filter (· < i), Q j
variable {k : ℕ}
end Weights
section Digits
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
end Digits
end Scaffold
end Nikodym


