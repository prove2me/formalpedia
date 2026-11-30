-- Prove2me | Definitions.hex_8a.hex_88.Def_Nikodym_Construction_Count
-- name    : Nikodym_Construction_Count
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T13:09:32.403282+00:00
-- url     : https://prove2.me/theorems/8a889152-7de4-5afd-b4f2-485b41bb0959
-- title:
--   Count
-- statement:
--   Definitions and structural lemmas for Count, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Count.lean

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
set_option autoImplicit true
open Finset Real
namespace Nikodym
namespace Scaffold
noncomputable def rho (n k : ℕ) : ℝ := 1 / (100 * (k + 1) * Real.sqrt n)
noncomputable def gamma : ℝ := 1 / 10
noncomputable def digitConst (n k : ℕ) (K₀ : ℝ) : ℝ := (rho n k / (2 * n * K₀)) ^ (n * k)
noncomputable def energyConst (n k : ℕ) (K₀ : ℝ) : ℝ := digitConst n k K₀ * (2 : ℝ)⁻¹ ^ k
noncomputable def traceConst (n : ℕ) (K₀ : ℝ) : ℝ :=
  (gamma / (2 * n * K₀)) ^ n / ((2 * n + 1) * gamma)
noncomputable def E01const (n k : ℕ) (K₀ : ℝ) : ℝ := traceConst n K₀ ^ k * energyConst n k K₀
section Count
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
end Count
section FixedScaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ}
end FixedScaffold
end Scaffold
end Nikodym


