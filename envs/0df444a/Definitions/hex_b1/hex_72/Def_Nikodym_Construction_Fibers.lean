-- Prove2me | Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
-- name    : Nikodym_Construction_Fibers
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:49:18.426959+00:00
-- url     : https://prove2.me/theorems/b1728de5-7492-50c9-896d-01c72d94b061
-- title:
--   Fibers
-- statement:
--   Definitions and structural lemmas for Fibers, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Fibers.lean

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
set_option autoImplicit true
namespace Nikodym
namespace Scaffold
section TraceFiber
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
end TraceFiber
section Radix
noncomputable def radix (n q k : ℕ) : Fin k → ℕ := fun i ↦ Params.Q n q (i.val + 1)
variable {n q k : ℕ}
end Radix
section DigitSpace
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
noncomputable def digitSpace (S : Scaffold b σ φ K₀ K₁) (n q k : ℕ) (ρ : ℝ) :
    Finset (Fin k → R) :=
  Fintype.piFinset fun i ↦ S.boxFinset (ρ * radix n q k i)
noncomputable def prefixSum (n q k : ℕ) (w : Fin k → R) (i : Fin k) : R :=
  ∑ j ∈ Finset.Iic i, (D (radix n q k) j : R) * w j
noncomputable def base (n q k : ℕ) (w : Fin k → R) : R := ∑ j, (D (radix n q k) j : R) * w j
noncomputable def color (σ : ι → R →+* ℝ) (n q k : ℕ) (w : Fin k → R) : Fin k → ℤ :=
  fun i ↦ ⌊trace σ (prefixSum n q k w i ^ 2)⌋
noncomputable def colorBox (n q k : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (0 : ℤ) ((Params.D n q (i.val + 2) : ℤ) ^ 2)
variable {n q k : ℕ} {ρ : ℝ}
variable (n q k)
variable {n q k}
end DigitSpace
end Scaffold
end Nikodym


